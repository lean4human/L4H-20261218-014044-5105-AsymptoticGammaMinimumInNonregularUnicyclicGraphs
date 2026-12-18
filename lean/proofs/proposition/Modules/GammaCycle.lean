import GammaExtremal

section
open SimpleGraph UnicyclicCherry
open scoped Finset

namespace UnicyclicPendant

variable {n : ℕ} {G : SimpleGraph (Fin n)} {v x y : Fin n}

def side (A : Finset (Fin n)) (x : Fin n) : ℕ := if x ∈ A then 1 else 0

def rest (v : Fin n) (A : Finset (Fin n)) := (Finset.univ.erase v) \ A

lemma card_rest {A : Finset (Fin n)} (hv : v ∉ A) :
    (rest v A).card + A.card = n - 1 := by
  have sub : A ⊆ Finset.univ.erase v := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, Finset.mem_univ _⟩
  have le := Finset.card_le_card sub
  unfold rest
  rw [Finset.card_sdiff_of_subset sub, Nat.sub_add_cancel le,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma cross_card {A : Finset (Fin n)} (hv : v ∉ A) :
    (crossPairs v (side A)).card = A.card * (rest v A).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij'
    (fun p _ => if p.1 < p.2 then p else p.swap)
    (fun p _ => if p.1 ∈ A then p else p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    simp [rest] at hp
    have hn : x ≠ y := by rintro rfl; exact hp.2.2 hp.1
    have hx : x ≠ v := by rintro rfl; exact hv hp.1
    dsimp
    split <;> simp [crossPairs, side, hp.1, hp.2.1, hp.2.2, hx] <;> omega
  · rintro ⟨x,y⟩ hp
    simp [crossPairs,side] at hp
    dsimp
    split <;> simp [rest] <;> grind
  · rintro ⟨x,y⟩ hp
    simp [rest] at hp
    dsimp
    split <;> simp [hp.1,hp.2.2]
  · rintro ⟨x,y⟩ hp
    have lt : x < y := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    dsimp
    split <;> simp [not_lt_of_ge lt.le]

theorem pendant [DecidableRel G.Adj] (conn : G.Connected)
    (hd : G.degree v = 2) (hx : G.Adj v x) (hl : G.degree x = 1) :
    mostafaProblemTwoBetweenness G v = (n : ℚ) - 2 := by
  obtain ⟨a,_,ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  have cut : Separation G v (side {x}) := by
    constructor
    · intro i j hi hj hij
      have ni : i ≠ x := by
        rintro rfl
        exact hj ((ha j hij).trans (ha v hx.symm).symm)
      have nj : j ≠ x := by
        rintro rfl
        exact hi ((ha i hij.symm).trans (ha v hx.symm).symm)
      simp [side,ni,nj]
    · intro i j hi hj eq
      left
      by_cases he : i = x
      · subst i
        simpa [side, eq_comm] using eq
      rcases UnicyclicTriangle.only_two hd hi hx he hj with h | h
      · exact h.symm
      · subst j
        simp [side,he] at eq
  have hnot : v ∉ ({x} : Finset (Fin n)) := by simpa using hx.ne
  rw [cut.score conn, cross_card hnot, Finset.card_singleton,Nat.one_mul]
  have he := card_rest hnot
  rw [Finset.card_singleton] at he
  have hv := v.isLt
  have hcard : (rest v {x}).card + 2 = n := by omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hcard

structure Split (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) : Prop where
  outside : v ∉ A
  left : A.Nonempty
  right : (rest v A).Nonempty
  edge : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → side A x = side A y

variable {A : Finset (Fin n)}

theorem branch_split [DecidableRel G.Adj] (he : Nat.card G.edgeSet = n)
    (hd : 3 ≤ G.degree v) : ∃ A, Split G v A := by
  classical
  let S : Set (Fin n) := {v}ᶜ
  let H := G.induce S
  have hn : 3 < n := by
    have hn := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hn
    omega
  have vs : Nat.card S = n - 1 := by
    rw [Nat.card_eq_fintype_card]
    unfold S
    rw [Fintype.card_compl_set, Fintype.card_fin]
    simp
  have null : ¬ H.Preconnected := by
    intro hp
    have nonempty : Nonempty S := Nat.card_pos_iff.mp (by omega : 0 < Nat.card S) |>.1
    have lower := (show H.Connected from ⟨hp⟩).card_vert_le_card_edgeSet_add_one
    have count : Nat.card H.edgeSet = n - G.degree v := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_induce_compl_singleton,
        card_edgeFinset_deleteIncidenceSet, edgeFinset_card, ← Nat.card_eq_fintype_card, he]
    omega
  unfold SimpleGraph.Preconnected at null
  push Not at null
  obtain ⟨p,q,hpq⟩ := null
  let B : Finset (Fin n) := Finset.univ.filter fun x => ∃ h : x ∈ S, H.Reachable p ⟨x,h⟩
  have hv : v ∉ B := by simp [B,S]
  have mem {u : Fin n} (hu : u ≠ v) : u ∈ B ↔ H.Reachable p ⟨u,hu⟩ := by
    simp [B, hu, S]
  refine ⟨B,hv,⟨p.val,(mem p.property).mpr (Reachable.refl _)⟩,?_,?_⟩
  · refine ⟨q.val,Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨q.property,Finset.mem_univ _⟩,fun h => hpq ((mem q.property).mp h)⟩⟩
  · intro x y hx hy hxy
    have adj : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
    have heq : x ∈ B ↔ y ∈ B := by
      rw [mem hx,mem hy]
      exact ⟨fun h => h.trans adj.reachable,fun h => h.trans adj.symm.reachable⟩
    simp [side,heq]

theorem Split.avoids (cut : Split G v A) (w : G.Walk x y)
    (h : v ∉ w.support) : side A x = side A y := by
  induction w with
  | nil => rfl
  | @cons x u y hu tail ih =>
    rw [Walk.support_cons,List.mem_cons,not_or] at h
    have hn : u ≠ v := fun e => h.2 (e ▸ tail.start_mem_support)
    exact (cut.edge x u (Ne.symm h.1) hn hu).trans (ih h.2)

def endpoints (v : Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)

noncomputable def weight (G : SimpleGraph (Fin n)) (v : Fin n) (p : Fin n × Fin n) : ℚ := by
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  let paths := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
  exact ((paths.filter (fun w => v ∈ w.support)).card : ℚ) / paths.card

lemma weight_pos (a : G.Adj v x) (b : G.Adj v y) (ne : x ≠ y) (no : ¬G.Adj x y) :
    0 < weight G v (x,y) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let w : G.Walk x y := Walk.cons a.symm (.cons b .nil)
  have hd : G.edist x y = 2 :=
    G.edist_eq_two_iff.mpr ⟨ne,no,⟨v,G.mem_commonNeighbors.mpr ⟨a.symm,b.symm⟩⟩⟩
  have hw : w ∈ G.finsetWalkLength (G.dist x y) x y :=
    mem_finsetWalkLength_iff.mpr (by simp [w, SimpleGraph.dist, hd])
  unfold weight
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨w, Finset.mem_filter.mpr ⟨hw, by simp [w]⟩⟩))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w,hw⟩))

def lower (A : Finset (Fin n)) (p : Fin n × Fin n) : ℚ :=
  if side A p.1 ≠ side A p.2 then 1 else 0

lemma lower_sum (hv : v ∉ A) :
    ∑ p ∈ endpoints v, lower A p = (A.card : ℚ) * (rest v A).card := by
  unfold lower
  rw [Finset.sum_boole, ← Nat.cast_mul, ← cross_card hv]
  rfl

theorem Split.weight_le (cut : Split G v A) (conn : G.Connected) (p : Fin n × Fin n)
    (_ : p ∈ endpoints v) : lower A p ≤ weight G v p := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let paths := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
  change lower A p ≤ ((paths.filter fun w => v ∈ w.support).card : ℚ) / paths.card
  unfold lower
  split
  · rename_i h
    have hall : paths.filter (fun w => v ∈ w.support) = paths :=
      Finset.filter_eq_self.mpr fun w _ => by_contra fun hno => h (cut.avoids w hno)
    obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist p.1 p.2
    have pos : 0 < (paths.card : ℚ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨w,mem_finsetWalkLength_iff.mpr hw⟩)
    rw [hall, div_self pos.ne']
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Split.product_le (cut : Split G v A) (conn : G.Connected) :
    (A.card : ℚ) * (rest v A).card ≤ mostafaProblemTwoBetweenness G v := by
  rw [← lower_sum cut.outside]
  exact Finset.sum_le_sum (cut.weight_le conn)

theorem Split.minimum (cut : Split G v A) :
    (n : ℚ) - 2 ≤ (A.card : ℚ) * (rest v A).card := by
  have l := Finset.card_pos.mpr cut.left
  have r := Finset.card_pos.mpr cut.right
  have h := card_rest cut.outside
  have bound : n ≤ A.card * (rest v A).card + 2 := by
    have e : n = (rest v A).card + A.card + 1 := by omega
    nlinarith [Nat.mul_le_mul_left A.card r]
  rw [sub_le_iff_le_add]
  exact_mod_cast bound

theorem branch_lower [DecidableRel G.Adj] (conn : G.Connected)
    (he : Nat.card G.edgeSet = n) (hd : 3 ≤ G.degree v) :
    (n : ℚ) - 2 ≤ mostafaProblemTwoBetweenness G v := by
  obtain ⟨A,cut⟩ := branch_split he hd
  exact cut.minimum.trans (cut.product_le conn)

theorem Split.clique (cut : Split G v A) (conn : G.Connected)
    (eq : mostafaProblemTwoBetweenness G v = (n : ℚ) - 2)
    (hx : G.Adj v x) (hy : G.Adj v y) (ne : x ≠ y) (same : side A x = side A y) :
    G.Adj x y := by
  have total : ∑ p ∈ endpoints v, lower A p = ∑ p ∈ endpoints v, weight G v p := by
    rw [lower_sum cut.outside]
    exact le_antisymm (cut.product_le conn) (eq.le.trans cut.minimum)
  have each := (Finset.sum_eq_sum_iff_of_le (cut.weight_le conn)).mp total
  have zero {a b : Fin n} (ha : G.Adj v a) (hb : G.Adj v b)
      (h : a < b) (s : side A a = side A b) : G.Adj a b := by
    by_contra bad
    have hmem : (a,b) ∈ endpoints v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ha.ne',hb.ne'⟩
    have hz : lower A (a,b) = 0 := by simp [lower,s]
    exact (weight_pos ha hb h.ne bad).ne' ((each _ hmem).symm.trans hz)
  rcases ne.lt_or_gt with h | h
  · exact zero hx hy h same
  · exact (zero hy hx h same.symm).symm

theorem Split.singleton (cut : Split G v A) (conn : G.Connected)
    (eq : mostafaProblemTwoBetweenness G v = (n : ℚ) - 2) :
    ∃ u : Fin n, u ≠ v ∧ ∀ i : Fin n, i ≠ v → (side A i = side A u ↔ i = u) := by
  have card := card_rest cut.outside
  have mn := (cut.product_le conn).trans eq.le
  have lr : A.card = 1 ∨ (rest v A).card = 1 := by
    by_contra! h
    have l := Finset.card_pos.mpr cut.left
    have r := Finset.card_pos.mpr cut.right
    have ll : 1 < (A.card : ℚ) := by exact_mod_cast (show 1 < A.card by omega)
    have rr : 1 < ((rest v A).card : ℚ) :=
      by exact_mod_cast (show 1 < (rest v A).card by omega)
    have sum : (n : ℚ) = (A.card : ℚ) + (rest v A).card + 1 := by
      exact_mod_cast (show n = A.card + (rest v A).card + 1 by omega)
    nlinarith [mul_pos (sub_pos.mpr ll) (sub_pos.mpr rr)]
  rcases lr with l | r
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp l
    have out := cut.outside
    rw [hu] at out
    refine ⟨u,by simpa [ne_comm] using out,?_⟩
    intro i _
    simp [side,hu]
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp r
    have hmem : u ∈ rest v A := by simp [hu]
    simp [rest] at hmem
    refine ⟨u,hmem.1,?_⟩
    intro i hi
    have h : i ∈ rest v A ↔ i = u := by rw [hu]; simp
    simp [rest,hi] at h
    simpa [side,hmem.2] using h

theorem branch_equality [DecidableRel G.Adj] (conn : G.Connected)
    (he : Nat.card G.edgeSet = n) (hd : 3 ≤ G.degree v)
    (eq : mostafaProblemTwoBetweenness G v = (n : ℚ) - 2) :
    ∃ u, G.Adj v u ∧ G.degree u = 1 ∧
      ∀ i j, G.Adj v i → G.Adj v j → i ≠ u → j ≠ u → i ≠ j → G.Adj i j := by
  obtain ⟨A,cut⟩ := branch_split he hd
  obtain ⟨u,un,uniq⟩ := cut.singleton conn eq
  have only : ∀ j, G.Adj u j → j = v := by
    intro j h
    by_contra hn
    exact h.ne' ((uniq j hn).mp <| cut.edge j u hn un h.symm)
  obtain ⟨j,hj⟩ := (conn u v).nonempty_neighborSet_left un
  have hu : G.Adj u v := (only j hj) ▸ (show G.Adj u j from hj)
  refine ⟨u,hu.symm,degree_eq_one_iff_existsUnique_adj.mpr ⟨v,hu,only⟩,?_⟩
  intro i j ai aj ni nj nij
  apply cut.clique conn eq ai aj nij
  have hai := mt (uniq i ai.ne').mp ni
  have haj := mt (uniq j aj.ne').mp nj
  unfold side at hai haj ⊢
  split_ifs at * <;> omega

theorem branch_triangle [DecidableRel G.Adj] (conn : G.Connected)
    (he : Nat.card G.edgeSet = n) (hd : 3 ≤ G.degree v)
    (eq : mostafaProblemTwoBetweenness G v = (n : ℚ) - 2) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  obtain ⟨u,hu,_,cl⟩ := branch_equality conn he hd eq
  have cnt : 1 < ((G.neighborFinset v).erase u).card := by
    have hm : u ∈ G.neighborFinset v := by simpa using hu
    rw [Finset.card_erase_of_mem hm,card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp cnt
  simp only [Finset.mem_erase,mem_neighborFinset] at ha hb
  exact ⟨a,b,ha.2,hb.2,cl a b ha.2 hb.2 ha.1 hb.1 ab⟩

theorem branch_strict [DecidableRel G.Adj] (conn : G.Connected)
    (he : Nat.card G.edgeSet = n) (hd : 3 ≤ G.degree v)
    (off : ¬ ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    (n : ℚ) - 2 < mostafaProblemTwoBetweenness G v :=
  lt_of_le_of_ne (branch_lower conn he hd) fun h => off (branch_triangle conn he hd h.symm)

theorem high_strict [DecidableRel G.Adj] (conn : G.Connected)
    (he : Nat.card G.edgeSet = n) (hd : 4 ≤ G.degree v) :
    (n : ℚ) - 2 < mostafaProblemTwoBetweenness G v := by
  have h3 : 3 ≤ G.degree v := by omega
  refine lt_of_le_of_ne (branch_lower conn he h3) ?_
  intro eq
  obtain ⟨u,hu,_,cl⟩ := branch_equality conn he h3 eq.symm
  have hm : u ∈ G.neighborFinset v := by simpa using hu
  have cnt : 2 < ((G.neighborFinset v).erase u).card := by
    rw [Finset.card_erase_of_mem hm,card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp cnt
  simp only [Finset.mem_erase,mem_neighborFinset] at ha hb hc
  have het : Nat.card G.edgeSet = Nat.card (Fin n) := by simpa using he
  have bad := UnicyclicTriangle.triangle_vertex conn het ha.2.symm
    (cl a b ha.2 hb.2 ha.1 hb.1 ab) hb.2.symm hb.2 hc.2
    (cl b c hb.2 hc.2 hb.1 hc.1 bc).symm
  exact bad.elim ha.2.ne' (fun h => h.elim ab ac)

end UnicyclicPendant

end

section
open SimpleGraph UnicyclicPendant
open scoped Classical

namespace UnicyclicTransport

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {x y z : Fin n} {σ : Equiv.Perm (Fin n)}

def Closed (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ ⦃x y⦄, x ∈ C → y ∈ C → ∀ w : G.Walk x y, w.length = G.dist x y →
    ∀ u ∈ w.support, u ∈ C

structure Symmetry (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : Prop where
  mem : ∀ u, σ u ∈ C ↔ u ∈ C
  edge : ∀ u ∈ C, ∀ v ∈ C, G.Adj (σ u) (σ v) ↔ G.Adj u v

theorem Symmetry.inverse (h : Symmetry G C σ) : Symmetry G C σ.symm where
  mem u := by simpa using (h.mem (σ.symm u)).symm
  edge u hu v hv := by
    have m (a : Fin n) (ha : a ∈ C) : σ.symm a ∈ C :=
      (h.mem _).mp (by simpa)
    simpa using (h.edge _ (m u hu) _ (m v hv)).symm

private theorem move (h : Symmetry G C σ) (w : G.Walk x y)
    (hw : ∀ u ∈ w.support, u ∈ C) :
    ∃ p : G.Walk (σ x) (σ y), p.support = w.support.map σ ∧ p.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x a y e tail ih =>
    have ht : ∀ u ∈ tail.support, u ∈ C := fun u hu => hw u (by simp [hu])
    obtain ⟨p,hp,hl⟩ := ih ht
    have e' := (h.edge x (hw x (by simp)) a (ht a tail.start_mem_support)).mpr e
    exact ⟨.cons e' p, by simp [hp,hl]⟩

private theorem dist_le (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) :
    G.dist (σ x) (σ y) ≤ G.dist x y := by
  obtain ⟨w, hw⟩ := conn.exists_walk_length_eq_dist x y
  obtain ⟨p,_,hl⟩ := move h w (cl hx hy w hw)
  exact (SimpleGraph.dist_le p).trans_eq (hl.trans hw)

theorem distance (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) :
    G.dist (σ x) (σ y) = G.dist x y := by
  refine le_antisymm (dist_le conn cl h hx hy) ?_
  simpa using dist_le conn cl h.inverse ((h.mem _).mpr hx) ((h.mem _).mpr hy)

noncomputable def via (G : SimpleGraph (Fin n)) (x y z : Fin n) :=
  (G.finsetWalkLength (G.dist x y) x y).filter fun w => z ∈ w.support

private theorem via_le (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) (z : Fin n) :
    (via G x y z).card ≤ (via G (σ x) (σ y) (σ z)).card := by
  have go (w : ↥(via G x y z)) :
      ∃ p : ↥(via G (σ x) (σ y) (σ z)), p.val.support = w.val.support.map σ := by
    obtain ⟨len,hit⟩ := Finset.mem_filter.mp w.property
    have eq := mem_finsetWalkLength_iff.mp len
    obtain ⟨p,hp,hl⟩ := move h w.val (cl hx hy w.val eq)
    refine ⟨⟨p, Finset.mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr ?_, ?_⟩⟩, hp⟩
    · rw [hl, eq, distance conn cl h hx hy]
    · rw [hp]
      exact List.mem_map.mpr ⟨z,hit,rfl⟩
  choose f hf using go
  apply Finset.card_le_card_of_injective (f := f)
  intro a b he
  apply Subtype.ext
  apply Walk.ext_support
  apply List.map_injective_iff.mpr σ.injective
  rw [← hf, ← hf, he]

theorem via_eq (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) (z : Fin n) :
    (via G x y z).card = (via G (σ x) (σ y) (σ z)).card := by
  refine le_antisymm (via_le conn cl h hx hy z) ?_
  refine (via_le conn cl h.inverse ((h.mem _).mpr hx) ((h.mem _).mpr hy) (σ z)).trans_eq ?_
  rw [σ.symm_apply_apply z]
  exact congrArg₂ (fun a b => (via G a b z).card)
    (σ.symm_apply_apply x) (σ.symm_apply_apply y)

private theorem via_start (G : SimpleGraph (Fin n)) (x y : Fin n) :
    via G x y x = G.finsetWalkLength (G.dist x y) x y :=
  Finset.filter_eq_self.mpr fun w _ => w.start_mem_support

theorem weight_eq (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) (z : Fin n) :
    weight G z (x,y) = weight G (σ z) (σ x,σ y) := by
  have num := via_eq conn cl h hx hy z
  have den := via_eq conn cl h hx hy x
  rw [via_start, via_start] at den
  change ((via G x y z).card : ℚ) / _ = ((via G (σ x) (σ y) (σ z)).card : ℚ) / _
  rw [num]
  exact congrArg (fun t : ℕ => ((via G (σ x) (σ y) (σ z)).card : ℚ) / t) den

end UnicyclicTransport

end

section
open SimpleGraph
namespace UnicyclicCore

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

structure Core (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop where
  cycle : ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.toSubgraph.verts = (C : Set (Fin n))
  connected : (G.induce (C : Set (Fin n))).Connected
  two : ∀ x ∈ C, (C.filter (G.Adj x)).card = 2
  bridge : ∀ x y, x ∉ C → G.Adj x y → G.IsBridge s(x,y)

variable {u x y : Fin n} {p : G.Walk u u}

/-- Deleting an edge outside the cycle preserves the cycle.  If it also
preserved connectivity, the resulting edge count would force a tree. -/
theorem bridge_of_notMem (conn : G.Connected) (count : Nat.card G.edgeSet = n)
    (hp : p.IsCycle) (e : G.Adj x y) (miss : s(x,y) ∉ p.edges) : G.IsBridge s(x,y) := by
  by_contra h
  let T := G.deleteEdges {s(x,y)}
  have ct : T.Connected := conn.preconnected.connected_deleteEdges_of_not_isBridge h
  have tree : T.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨ct, ?_⟩
    have lt : Nat.card T.edgeSet < Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
      exact Finset.card_lt_card <| by simpa [T, deleteEdges, edgeFinset]
    have := ct.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at this ⊢
    omega
  have keep : ∀ f ∈ p.edges, f ∈ T.edgeSet := by
    intro f hf
    rw [show T = _ from rfl, edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet hf, fun eq => miss ((Set.mem_singleton_iff.mp eq) ▸ hf)⟩
  exact tree.2 (p.transfer T keep) (hp.transfer keep)

theorem cycle_adj (conn : G.Connected) (count : Nat.card G.edgeSet = n)
    (hp : p.IsCycle) (hx : x ∈ p.toSubgraph.verts) (hy : y ∈ p.toSubgraph.verts)
    (e : G.Adj x y) : p.toSubgraph.Adj x y := by
  rw [Walk.adj_toSubgraph_iff_mem_edges]
  by_contra miss
  have b := bridge_of_notMem conn count hp e miss
  let f : p.toSubgraph.coe →g G.deleteEdges {s(x,y)} :=
    ⟨Subtype.val, fun {a b} h => deleteEdges_adj.mpr
      ⟨p.toSubgraph.adj_sub h, fun eq => miss ((Set.mem_singleton_iff.mp eq) ▸
        Walk.adj_toSubgraph_iff_mem_edges.mp h)⟩⟩
  exact isBridge_iff.mp b ((p.toSubgraph_connected ⟨x,hx⟩ ⟨y,hy⟩).map f)

theorem exists_core (conn : G.Connected) (count : Nat.card G.edgeSet = n) :
    ∃ C, Core G C := by
  have cyclic : ¬G.IsAcyclic := by
    intro h
    have sz := (isTree_iff_connected_and_card.mp (show G.IsTree from ⟨conn,h⟩)).2
    rw [Nat.card_fin] at sz
    omega
  unfold IsAcyclic at cyclic
  push Not at cyclic
  obtain ⟨u,p,hp⟩ := cyclic
  let C := p.toSubgraph.verts.toFinset
  have verts : p.toSubgraph.verts = (C : Set (Fin n)) := by simp [C]
  refine ⟨C, ⟨u,p,hp,verts⟩, verts ▸ p.toSubgraph_connected.induce_verts, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ p.toSubgraph.verts := by rwa [verts]
    have eq : (↑(C.filter (G.Adj x)) : Set (Fin n)) = p.toSubgraph.neighborSet x := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => cycle_adj conn count hp hx' (by rw [verts]; exact h.1) h.2,
        fun h => ⟨by rw [← Finset.mem_coe, ← verts]; exact h.snd_mem, p.toSubgraph.adj_sub h⟩⟩
    rw [← Set.ncard_coe_finset, eq]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx')
  · intro x y hx e
    apply bridge_of_notMem conn count hp e
    intro hem
    apply hx
    rw [← Finset.mem_coe, ← verts]
    exact (Walk.adj_toSubgraph_iff_mem_edges.mpr hem).fst_mem

end UnicyclicCore

end

section
open SimpleGraph
open scoped Classical

namespace UnicyclicCore

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {x y : Fin n}

/-- Leaving the cycle on a simple path between cycle vertices would
require crossing the first departing edge twice. -/
theorem Core.path_closed (h : Core G C) (hx : x ∈ C) (hy : y ∈ C)
    (p : G.Walk x y) (hp : p.IsPath) : ∀ v ∈ p.support, v ∈ C := by
  induction p with
  | nil => simpa using hx
  | @cons a b c e p ih =>
    have nd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at nd
    have hb : b ∈ C := by
      by_contra miss
      have br := h.bridge b a miss e.symm
      have bc : (G.deleteEdges {s(b,a)}).Reachable b c :=
        reachable_deleteEdges_iff_exists_walk.mpr
          ⟨p, fun mem => nd.1 (p.snd_mem_support_of_mem_edges mem)⟩
      let f : G.induce (C : Set (Fin n)) →g G.deleteEdges {s(b,a)} :=
        ⟨Subtype.val, fun {u v} huv => deleteEdges_adj.mpr ⟨huv, by
          have ub : u.val ≠ b := fun eq => miss (eq ▸ (show u.val ∈ C from u.property))
          have vb : v.val ≠ b := fun eq => miss (eq ▸ (show v.val ∈ C from v.property))
          simp [ub,vb]⟩⟩
      exact isBridge_iff.mp br (bc.trans ((h.connected ⟨c,hy⟩ ⟨a,hx⟩).map f))
    intro z hz
    rcases List.mem_cons.mp (show z ∈ a :: p.support from hz) with rfl|hit
    · exact hx
    · exact ih hb hy (p.isPath_def.mpr nd.2) z hit

theorem Core.chart (h : Core G C) :
    ∃ m : ℕ, ∃ e : Fin (m+3) ≃ C, ∀ i, G.Adj (e i).val (e (i+1)).val := by
  obtain ⟨u,p,hp,hv⟩ := h.cycle
  have len := hp.three_le_length
  let m := p.length - 3
  have sz : p.length = m + 3 := by dsimp [m]; omega
  let f : Fin (m+3) → C := fun i => ⟨p.getVert i.val, by
    rw [← Finset.mem_coe, ← hv, p.mem_verts_toSubgraph]
    exact p.getVert_mem_support _⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val eq)
  have onto : Function.Surjective f := by
    intro a
    have ha : a.val ∈ p.support := by
      rw [← p.mem_verts_toSubgraph, hv]
      exact a.property
    obtain ⟨i,hi,hle⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    rcases hle.lt_or_eq with lt|eq
    · exact ⟨⟨i,by omega⟩, Subtype.ext hi⟩
    · rw [eq,p.getVert_length] at hi
      exact ⟨0,Subtype.ext (show p.getVert 0 = a.val by simpa using hi)⟩
  refine ⟨m,Equiv.ofBijective f ⟨inj,onto⟩,?_⟩
  intro i
  change G.Adj (p.getVert i.val) (p.getVert (i+1).val)
  have wrap : p.getVert (i+1).val = p.getVert (i.val+1) := by
    rw [Fin.val_add_one]
    split
    · have eq : i.val + 1 = p.length := by simp_all [Fin.ext_iff]
      simp [eq]
    · rfl
  rw [wrap]
  exact p.adj_getVert_succ (by omega)

theorem Core.chart_adj (h : Core G C) {m : ℕ} (e : Fin (m+3) ≃ C)
    (step : ∀ i, G.Adj (e i).val (e (i+1)).val) (i j : Fin (m+3)) :
    G.Adj (e i).val (e j).val ↔ j = i - 1 ∨ j = i + 1 := by
  have inj : Function.Injective (fun k => (e k).val) :=
    Subtype.val_injective.comp e.injective
  have diff : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  have left : G.Adj (e i).val (e (i-1)).val := by simpa using (step (i-1)).symm
  have eq : {(e (i-1)).val, (e (i+1)).val} = C.filter (G.Adj (e i).val) := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨(e _).property, left⟩
      · exact Finset.mem_filter.mpr ⟨(e _).property, step i⟩
    · rw [h.two _ (e i).property, Finset.card_pair (inj.ne diff)]
  have hit := Finset.mem_filter (s := C) (p := G.Adj (e i).val) (a := (e j).val)
  rw [← eq, Finset.mem_insert, Finset.mem_singleton, and_iff_right (e j).property] at hit
  exact hit.symm.trans (or_congr inj.eq_iff inj.eq_iff)

private theorem rotate (h : Core G C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ σ : Equiv.Perm (Fin n), (∀ v, σ v ∈ C ↔ v ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, G.Adj (σ u) (σ v) ↔ G.Adj u v) ∧ σ x = y := by
  obtain ⟨m,e,step⟩ := h.chart
  let a : C := ⟨x,hx⟩
  let b : C := ⟨y,hy⟩
  let d := e.symm b - e.symm a
  let f : Equiv.Perm C := (e.symm.trans (Equiv.addRight d)).trans e
  let σ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (p := fun u => u ∈ C) f
  have act (z : C) : σ z.val = (e (e.symm z + d)).val :=
    Equiv.Perm.ofSubtype_apply_coe f z
  refine ⟨σ,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ C
    · exact iff_of_true (by rw [act ⟨z,hz⟩]; exact (e _).property) hz
    · change Equiv.Perm.ofSubtype f z ∈ C ↔ z ∈ C
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem f hz]
  · intro u hu v hv
    have go (r s : C) : G.Adj (σ r.val) (σ s.val) ↔ G.Adj r.val s.val := by
      obtain ⟨i,rfl⟩ := e.surjective r
      obtain ⟨j,rfl⟩ := e.surjective s
      rw [act,act,e.symm_apply_apply,e.symm_apply_apply,h.chart_adj e step,h.chart_adj e step]
      rw [add_sub_right_comm, add_right_comm i d, add_left_inj, add_left_inj]
    exact go ⟨u,hu⟩ ⟨v,hv⟩
  · change σ a.val = b.val
    rw [act]
    simp [d]

theorem Core.closed (h : Core G C) : UnicyclicTransport.Closed G C :=
  fun _ _ hx hy p len => h.path_closed hx hy p (p.isPath_of_length_eq_dist len)

theorem Core.symmetry (h : Core G C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ σ, UnicyclicTransport.Symmetry G C σ ∧ σ x = y := by
  obtain ⟨σ,mem,edge,eq⟩ := rotate h hx hy
  exact ⟨σ,⟨mem,edge⟩,eq⟩

theorem Core.propagate (h : Core G C) {P : Fin n → Prop}
    (hx : x ∈ C) (px : P x)
    (step : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → P u → P v) :
    ∀ y ∈ C, P y := by
  have along (a b : C) (p : (G.induce (C : Set (Fin n))).Walk a b) :
      P a.val → P b.val := by
    induction p with
    | nil => exact id
    | @cons u v _ e _ ih =>
      exact fun pu => ih (step _ u.property _ v.property e pu)
  intro y hy
  obtain ⟨p⟩ := h.connected ⟨x,hx⟩ ⟨y,hy⟩
  exact along ⟨x,hx⟩ ⟨y,hy⟩ p px

theorem Core.triangle_card (h : Core G C) {a b c : Fin n}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (ab : G.Adj a b)
    (bc : G.Adj b c) (ca : G.Adj c a) : C.card = 3 := by
  have two {u v w z : Fin n} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
      (hz : z ∈ C) (uv : G.Adj u v) (uw : G.Adj u w) (vw : v ≠ w) (uz : G.Adj u z) :
      z = v ∨ z = w := by
    have eq : {v,w} = C.filter (G.Adj u) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨hv,uv⟩
        · exact Finset.mem_filter.mpr ⟨hw,uw⟩
      · rw [h.two _ hu,Finset.card_pair vw]
    have hit : z ∈ C.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hz,uz⟩
    simpa [←eq] using hit
  have all : ∀ y ∈ C, y = a ∨ y = b ∨ y = c := by
    refine h.propagate (P := fun y => y = a ∨ y = b ∨ y = c) ha (.inl rfl) ?_
    intro u _ v hv e hu
    rcases hu with rfl|rfl|rfl
    · exact .inr (two ha hb hc hv ab ca.symm bc.ne e)
    · exact (two hb ha hc hv ab.symm bc ca.ne' e).imp_right Or.inr
    · exact (two hc ha hb hv ca bc.symm ab.ne e).imp_right Or.inl
  have eq : C = {a,b,c} := by
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact ⟨all z, by rintro (rfl|rfl|rfl) <;> assumption⟩
  rw [eq]
  simp [ab.ne,bc.ne,ca.ne']

end UnicyclicCore

end
