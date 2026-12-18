import GammaCycle

section
open SimpleGraph UnicyclicPendant

namespace UnicyclicEdge

variable {n : ℕ} {G : SimpleGraph (Fin n)} {v r w x y : Fin n} {C A : Finset (Fin n)}

theorem through_neighbor [DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ≠ v) (hy : y ≠ v)
    (hv : v ∈ p.support) : r ∈ p.support := by
  induction p with
  | nil => exact (hx (Walk.mem_support_nil_iff.mp hv).symm).elim
  | @cons a u b h tail ih =>
    have nd := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at nd
    rw [Walk.support_cons,List.mem_cons] at hv ⊢
    have hv' := hv.resolve_left hx.symm
    by_cases hu : u = v
    · subst u
      cases tail with
      | nil => exact (hy rfl).elim
      | @cons _ c _ hc rest =>
        have hn : a ≠ c := by
          rintro rfl
          exact nd.1 (by simp)
        exact (UnicyclicTriangle.only_two deg h.symm hc hn e.symm).imp_right
          (fun eq => by simp [eq])
    · exact Or.inr (ih (tail.isPath_def.mpr nd.2) hu hy hv')

noncomputable def pair (G : SimpleGraph (Fin n)) (z x y : Fin n) : ℚ :=
  if x = y ∨ x = z ∨ y = z then 0 else weight G z (min x y, max x y)

theorem pair_symm (G : SimpleGraph (Fin n)) (z x y : Fin n) :
    pair G z x y = pair G z y x := by
  unfold pair
  rw [min_comm, max_comm]
  split_ifs <;> grind

theorem pair_nonneg (G : SimpleGraph (Fin n)) (z x y : Fin n) :
    0 ≤ pair G z x y := by
  unfold pair weight
  split
  · exact le_rfl
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pair_le_one (G : SimpleGraph (Fin n)) (z x y : Fin n) :
    pair G z x y ≤ 1 := by
  unfold pair weight
  split
  · exact zero_le_one
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

private theorem weight_le [adj : DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (hx : x ≠ v) (hy : y ≠ v) : weight G v (x,y) ≤ weight G r (x,y) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  unfold weight
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p h
  obtain ⟨hg,hv⟩ := Finset.mem_filter.mp h
  have hp := p.isPath_of_length_eq_dist (mem_finsetWalkLength_iff.mp hg)
  exact Finset.mem_filter.mpr ⟨hg,@through_neighbor n G v r x y adj deg e p hp hx hy hv⟩

theorem weight_symm (G : SimpleGraph (Fin n)) (v x y : Fin n) :
    weight G v (x,y) = weight G v (y,x) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let paths := fun a b => G.finsetWalkLength (G.dist a b) a b
  have rev {a b : Fin n} (p : G.Walk a b) : p.reverse ∈ paths b a ↔ p ∈ paths a b := by
    simp [paths,mem_finsetWalkLength_iff,SimpleGraph.dist_comm (u := b) (v := a)]
  have all : (paths x y).card = (paths y x).card := by
    refine Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse)
      (fun p h => (rev p).mpr h) (fun p h => (rev p).mpr h) ?_ ?_ <;> simp
  have hit : ((paths x y).filter (fun p => v ∈ p.support)).card =
      ((paths y x).filter (fun p => v ∈ p.support)).card := by
    refine Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse)
      ?_ ?_ ?_ ?_ <;> simp [rev]
  unfold weight
  dsimp only
  exact congrArg₂ (fun a b : ℕ => (a : ℚ) / b) hit all

theorem pair_eq_weight (h : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    pair G v x y = weight G v (x,y) := by
  simp only [pair,h,hx,hy,false_or,↓reduceIte]
  rcases h.lt_or_gt with hlt | hgt
  · rw [min_eq_left hlt.le,max_eq_right hlt.le]
  · rw [min_eq_right hgt.le,max_eq_left hgt.le,weight_symm]

theorem pair_le [DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (hx : x ≠ r) (hy : y ≠ r) : pair G v x y ≤ pair G r x y := by
  by_cases h : x = y ∨ x = v ∨ y = v
  · rw [pair,ite_eq_left h]
    exact pair_nonneg _ _ _ _
  push Not at h
  simp only [pair,h.1,h.2.1,h.2.2,hx,hy,false_or,↓reduceIte]
  rcases h.1.lt_or_gt with hlt | hgt
  · rw [min_eq_left hlt.le,max_eq_right hlt.le]
    exact weight_le deg e h.2.1 h.2.2
  · rw [min_eq_right hgt.le,max_eq_left hgt.le]
    exact weight_le deg e h.2.2 h.2.1

noncomputable def inside (G : SimpleGraph (Fin n)) (v : Fin n) (C : Finset (Fin n)) : ℚ :=
  ∑ x ∈ C, ∑ y ∈ C, pair G v x y

noncomputable def row (G : SimpleGraph (Fin n)) (r v : Fin n) (C : Finset (Fin n))
    (x : Fin n) := ∑ y ∈ C, (pair G r x y - pair G v x y)

theorem row_le_loss [DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (hr : r ∈ C) (hx : x ∉ C) : -1 ≤ row G r v C x := by
  have xn : x ≠ r := fun h => hx (h ▸ hr)
  unfold row
  rw [← Finset.add_sum_erase _ _ hr]
  have first := pair_le_one G v x r
  have second := pair_nonneg G r x r
  have rest : 0 ≤ ∑ y ∈ C.erase r, (pair G r x y - pair G v x y) :=
    Finset.sum_nonneg fun y hy => sub_nonneg.mpr (pair_le deg e xn (Finset.mem_erase.mp hy).1)
  linarith

private theorem dist_through (p : G.Walk x y) (hp : p.length = G.dist x y)
    (hv : v ∈ p.support) : G.dist x y = G.dist x v + G.dist v y := by
  rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hv),
      ← length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hv),
      ← Walk.length_append]
  simp [hp]

private theorem forced_dist (conn : G.Connected) (forced : ∀ p : G.Walk x y, r ∈ p.support) :
    G.dist x y = G.dist x r + G.dist r y := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
  exact dist_through p hp (forced p)

private theorem pair_one (conn : G.Connected) (h : x ≠ y) (hx : x ≠ r) (hy : y ≠ r)
    (forced : ∀ p : G.Walk x y, r ∈ p.support) : pair G r x y = 1 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let paths := G.finsetWalkLength (G.dist x y) x y
  rw [pair_eq_weight h hx hy]
  change ((paths.filter fun w => r ∈ w.support).card : ℚ) / paths.card = 1
  have hall : paths.filter (fun p => r ∈ p.support) = paths :=
    Finset.filter_eq_self.mpr fun p _ => forced p
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
  have pos : 0 < (paths.card : ℚ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨p,mem_finsetWalkLength_iff.mpr hp⟩)
  rw [hall,div_self pos.ne']

private theorem pair_zero (lt : G.dist x y < G.dist x v + G.dist v y) :
    pair G v x y = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : x = y ∨ x = v ∨ y = v
  · exact ite_eq_left h
  push Not at h
  rw [pair_eq_weight h.1 h.2.1 h.2.2]
  let paths := G.finsetWalkLength (G.dist x y) x y
  change ((paths.filter fun w => v ∈ w.support).card : ℚ) / paths.card = 0
  have hempty : paths.filter (fun p => v ∈ p.support) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun p hp hv => lt.ne (dist_through p (mem_finsetWalkLength_iff.mp hp) hv)
  simp [hempty]

theorem row_nonneg [DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (hr : r ∈ C) (hx : x ∉ C) (no : pair G v x r = 0) : 0 ≤ row G r v C x := by
  have xn : x ≠ r := fun h => hx (h ▸ hr)
  refine Finset.sum_nonneg fun y _ => sub_nonneg.mpr ?_
  by_cases yr : y = r
  · rw [yr,no]
    exact pair_nonneg _ _ _ _
  exact pair_le deg e xn yr

theorem row_neighbor [DecidableRel G.Adj] (conn : G.Connected)
    (deg : G.degree v = 2) (e : G.Adj r v) (f : G.Adj r w) (ne : v ≠ w)
    (hr : r ∈ C) (hv : v ∈ C) (hx : x ∉ C)
    (forced : ∀ y ∈ C, ∀ p : G.Walk x y, w ∈ p.support) : 0 ≤ row G r v C x := by
  apply row_nonneg deg e hr hx
  apply pair_zero
  rw [forced_dist conn (forced r hr),forced_dist conn (forced v hv),
      dist_eq_one_iff_adj.mpr f.symm, dist_eq_one_iff_adj.mpr e.symm]
  have := conn.pos_dist_of_ne ne.symm
  omega

theorem row_root [DecidableRel G.Adj] (conn : G.Connected)
    (deg : G.degree v = 2) (e : G.Adj r v) (f : G.Adj r w) (ne : v ≠ w)
    (hr : r ∈ C) (hv : v ∈ C) (hw : w ∈ C) (hx : x ∉ C)
    (forced : ∀ y ∈ C, ∀ p : G.Walk x y, r ∈ p.support) : 2 ≤ row G r v C x := by
  have xr : x ≠ r := fun h => hx (h ▸ hr)
  have xv : x ≠ v := fun h => hx (h ▸ hv)
  have xw : x ≠ w := fun h => hx (h ▸ hw)
  have no : pair G v x r = 0 := by
    apply pair_zero
    rw [forced_dist conn (forced v hv), dist_eq_one_iff_adj.mpr e,
        dist_eq_one_iff_adj.mpr e.symm]
    omega
  have now : pair G v x w = 0 := by
    apply pair_zero
    rw [forced_dist conn (forced w hw),forced_dist conn (forced v hv),
        dist_eq_one_iff_adj.mpr f,dist_eq_one_iff_adj.mpr e]
    have := conn.pos_dist_of_ne ne
    omega
  have nn (y : Fin n) : 0 ≤ pair G r x y - pair G v x y := by
    apply sub_nonneg.mpr
    by_cases yr : y = r
    · rw [yr,no]
      exact pair_nonneg _ _ _ _
    exact pair_le deg e xr yr
  unfold row
  rw [← Finset.add_sum_erase _ _ hv,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm,hw⟩),
      pair_one conn xv xr e.ne' (forced v hv),pair_one conn xw xr f.ne' (forced w hw),
      now,show pair G v x v = 0 by simp [pair]]
  have rest := Finset.sum_nonneg (s := (C.erase v).erase w) (fun y _ => nn y)
  linarith

private theorem twice (G : SimpleGraph (Fin n)) (v : Fin n) :
    (∑ x, ∑ y, pair G v x y) = 2 * mostafaProblemTwoBetweenness G v := by
  let f (x y : Fin n) := if x < y ∧ x ≠ v ∧ y ≠ v then weight G v (x,y) else 0
  have partialSum : ∑ x, ∑ y, f x y = mostafaProblemTwoBetweenness G v := by
    change _ = ∑ p ∈ endpoints v, weight G v p
    rw [endpoints, Finset.sum_filter,Fintype.sum_prod_type]
  have eq (x y : Fin n) : pair G v x y = f x y + f y x := by
    by_cases h : x = y ∨ x = v ∨ y = v
    · rw [pair,ite_eq_left h]
      unfold f
      split_ifs <;> grind
    push Not at h
    rw [pair_eq_weight h.1 h.2.1 h.2.2]
    rcases h.1.lt_or_gt with hlt|hgt
    · simp [f,hlt,h.2.1,h.2.2,not_lt_of_ge hlt.le]
    · rw [weight_symm]
      simp [f,hgt,h.2.1,h.2.2,not_lt_of_ge hgt.le]
  simp_rw [eq,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => f y x),partialSum,two_mul]

private theorem split_score (G : SimpleGraph (Fin n)) (v : Fin n) (C : Finset (Fin n)) :
    2 * mostafaProblemTwoBetweenness G v =
      inside G v C + 2 * (∑ x ∈ Cᶜ, ∑ y ∈ C, pair G v x y) + inside G v Cᶜ := by
  have split (x : Fin n) : (∑ y, pair G v x y) =
      (∑ y ∈ C, pair G v x y) + ∑ y ∈ Cᶜ, pair G v x y :=
    (Finset.sum_add_sum_compl C (pair G v x)).symm
  have swap : (∑ x ∈ C, ∑ y ∈ Cᶜ, pair G v x y) =
      ∑ x ∈ Cᶜ, ∑ y ∈ C, pair G v x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => pair_symm _ _ _ _
  rw [← twice,← Finset.sum_add_sum_compl C]
  simp_rw [split,Finset.sum_add_distrib]
  rw [swap]
  unfold inside
  ring

theorem rows_le [DecidableRel G.Adj] (deg : G.degree v = 2) (e : G.Adj r v)
    (hr : r ∈ C) (equal : inside G r C = inside G v C) :
    (∑ x ∈ Cᶜ, row G r v C x) ≤
      mostafaProblemTwoBetweenness G r - mostafaProblemTwoBetweenness G v := by
  have le : inside G v Cᶜ ≤ inside G r Cᶜ := by
    have nr (a) (ha : a ∈ Cᶜ) : a ≠ r := fun h => (Finset.mem_compl.mp ha) (h ▸ hr)
    exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      pair_le deg e (nr x hx) (nr y hy)
  unfold row
  simp_rw [Finset.sum_sub_distrib]
  linarith [split_score G r C,split_score G v C]

def fiber (C : Finset (Fin n)) (root : Fin n → Fin n) (r : Fin n) :=
  Cᶜ.filter fun x => root x = r

/-- The root gains two from its own attachment. The other adjacent attachment
    causes no loss. Each remaining off-cycle vertex costs at most one. -/
theorem gap [DecidableRel G.Adj] {root : Fin n → Fin n} (conn : G.Connected)
    (deg : G.degree v = 2) (e : G.Adj r v) (f : G.Adj r w) (ne : v ≠ w)
    (hr : r ∈ C) (hv : v ∈ C) (hw : w ∈ C) (equal : inside G r C = inside G v C)
    (attach : ∀ x ∉ C, ∀ y ∈ C, ∀ p : G.Walk x y, root x ∈ p.support) :
    3 * ((fiber C root r).card : ℚ) + (fiber C root w).card - Cᶜ.card ≤
      mostafaProblemTwoBetweenness G r - mostafaProblemTwoBetweenness G v := by
  have est : (∑ x ∈ Cᶜ, (3 * (if root x = r then (1:ℚ) else 0) +
      (if root x = w then (1:ℚ) else 0) - 1)) ≤ ∑ x ∈ Cᶜ, row G r v C x := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hout := Finset.mem_compl.mp hx
    have a := attach x hout
    by_cases i : root x = r
    · rw [i] at a
      rw [i, ite_eq_left rfl, ite_eq_right f.ne]
      linarith [row_root conn deg e f ne hr hv hw hout a]
    by_cases j : root x = w
    · rw [j] at a
      simpa [j,f.ne'] using row_neighbor conn deg e f ne hr hv hout a
    simpa [i,j] using row_le_loss deg e hr hout
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,mul_one] at est
  exact est.trans (rows_le deg e hr equal)

end UnicyclicEdge

end

section
open SimpleGraph UnicyclicCore
namespace UnicyclicEdge

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {x y r : Fin n}

private theorem first_edge (core : Core G C) (hx : x ∉ C) (hr : r ∈ C) (e : G.Adj x r)
    (hy : y ∈ C) (p : G.Walk x y) : r ∈ p.support := by
  let f : G.induce (C : Set (Fin n)) →g G.deleteEdges {s(x,r)} :=
    ⟨Subtype.val, fun {a b} h => deleteEdges_adj.mpr
      ⟨h, fun eq => by
        have hm : x ∈ s(a.val,b.val) := by rw [Set.mem_singleton_iff.mp eq]; simp
        rcases Sym2.mem_iff.mp hm with ha|hb
        · exact hx (ha.symm ▸ a.property)
        · exact hx (hb.symm ▸ b.property)⟩⟩
  have last : (G.deleteEdges {s(x,r)}).Reachable y r :=
    (core.connected ⟨y,hy⟩ ⟨r,hr⟩).map f
  have mem : s(x,r) ∈ p.edges := by
    by_contra no
    exact isBridge_iff.mp (core.bridge x r hx e)
      ((reachable_deleteEdges_iff_exists_walk.mpr ⟨p,no⟩).trans last)
  exact p.mem_verts_toSubgraph.mp (Walk.adj_toSubgraph_iff_mem_edges.mpr mem).snd_mem

private theorem first_entry (core : Core G C) (hx : x ∉ C) (hy : y ∈ C) (p : G.Walk x y) :
    ∃ r ∈ C, (∃ a ∉ C, G.Adj a r) ∧ ∀ z ∈ C, ∀ q : G.Walk x z, r ∈ q.support := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons a b y h p ih =>
    by_cases hb : b ∈ C
    · exact ⟨b,hb,⟨a,hx,h⟩,fun _ hz q => first_edge core hx hb h hz q⟩
    obtain ⟨r,hr,ha,force⟩ := ih hb hy
    refine ⟨r,hr,ha,fun z hz q => ?_⟩
    have hit := force z hz (.cons h.symm q)
    rw [Walk.support_cons,List.mem_cons] at hit
    exact hit.resolve_left (fun eq => hb (eq ▸ hr))

/-- For each external vertex, select the cycle vertex through which every
walk into the cycle passes. The function is unrestricted on the cycle. -/
theorem exists_root (conn : G.Connected) (core : Core G C) :
    ∃ root : Fin n → Fin n,
      (∀ x ∉ C, root x ∈ C ∧ ∃ a ∉ C, G.Adj a (root x)) ∧
      (∀ x ∉ C, ∀ y ∈ C, ∀ p : G.Walk x y, root x ∈ p.support) := by
  classical
  obtain ⟨⟨y,hy⟩⟩ := core.connected.nonempty
  have entry (x : Fin n) : ∃ r, x ∉ C →
      r ∈ C ∧ (∃ a ∉ C, G.Adj a r) ∧ ∀ z ∈ C, ∀ q : G.Walk x z, r ∈ q.support := by
    by_cases hx : x ∈ C
    · exact ⟨x,fun out => (out hx).elim⟩
    obtain ⟨p⟩ := conn x y
    obtain ⟨r,hr,ha,force⟩ := first_entry core hx hy p
    exact ⟨r,fun _ => ⟨hr,ha,force⟩⟩
  choose root hroot using entry
  exact ⟨root,fun x hx => ⟨(hroot x hx).1,(hroot x hx).2.1⟩,fun x hx => (hroot x hx).2.2⟩

end UnicyclicEdge

end

section
open SimpleGraph UnicyclicCore
open scoped Classical

namespace UnicyclicEdge

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {root : Fin n → Fin n} {r x y z : Fin n}

theorem split_degree (core : Core G C) (hr : r ∈ C) :
    G.degree r = 2 + (Cᶜ.filter (G.Adj r)).card := by
  have all : Finset.univ.filter (G.Adj r) = G.neighborFinset r := by
    ext a
    simp
  rw [← card_neighborFinset_eq_degree,← all,← core.two r hr]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
    ← Finset.filter_union, Finset.union_compl]

theorem root_mass (h : mostafaProblemTwoEligible G) (core : Core G C)
    (en : ∀ x ∉ C, root x ∈ C ∧ ∃ a ∉ C, G.Adj a (root x))
    (attach : ∀ x ∉ C, ∀ y ∈ C, ∀ p : G.Walk x y, root x ∈ p.support) :
    let R := C.filter fun x => 3 ≤ G.degree x
    R.Nonempty ∧ (∀ r ∈ R, 0 < (fiber C root r).card) ∧
      (∑ r ∈ R, (fiber C root r).card) = Cᶜ.card := by
  let R := C.filter fun x => 3 ≤ G.degree x
  have maps : Set.MapsTo root (Cᶜ : Finset (Fin n)) R := by
    intro a ha
    obtain ⟨hr,b,hb,eb⟩ := en a (Finset.mem_compl.mp ha)
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    have pos : 0 < (Cᶜ.filter (G.Adj (root a))).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hb,eb.symm⟩⟩
    rw [split_degree core hr]
    omega
  refine ⟨?_,?_,(Finset.card_eq_sum_card_fiberwise maps).symm⟩
  · by_contra empty
    have all (a) : a ∈ C := by
      by_contra ha
      exact empty ⟨root a,maps (Finset.mem_compl.mpr ha)⟩
    have two (a) : G.degree a = 2 := by
      have low : ¬3 ≤ G.degree a :=
        fun ha => empty ⟨a,Finset.mem_filter.mpr ⟨all a,ha⟩⟩
      have := split_degree core (all a)
      omega
    obtain ⟨a,b,hab⟩ := h.2.2.2
    exact hab ((two a).trans (two b).symm)
  · intro a ha
    obtain ⟨hc,high⟩ := Finset.mem_filter.mp ha
    have pos : 0 < (Cᶜ.filter (G.Adj a)).card := by
      rw [split_degree core hc] at high
      omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
    obtain ⟨out,eb⟩ := Finset.mem_filter.mp hb
    have hb' := Finset.mem_compl.mp out
    have hit := attach b hb' a hc (.cons eb.symm .nil)
    have nb : root b ≠ b := fun eq => hb' (eq ▸ (en b hb').1)
    have eq : root b = a := by simpa [nb] using hit
    exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨out,eq⟩⟩

private theorem avoid (conn : G.Connected) (core : Core G C) (hx : x ∉ C)
    (hz : z ∈ C) (ne : y ≠ x) (near : y ∈ C ∨ G.dist y z ≤ G.dist x z) (w : Fin n) :
    (G.deleteEdges {s(x,w)}).Reachable y z := by
  rcases near with hy | le
  · let f : G.induce (C : Set (Fin n)) →g G.deleteEdges {s(x,w)} :=
      ⟨Subtype.val, fun {a b} h => deleteEdges_adj.mpr
        ⟨h, fun eq => by
          have hm : x ∈ s(a.val,b.val) := by rw [Set.mem_singleton_iff.mp eq]; simp
          rcases Sym2.mem_iff.mp hm with ha|hb
          · exact hx (ha.symm ▸ a.property)
          · exact hx (hb.symm ▸ b.property)⟩⟩
    exact (core.connected ⟨y,hy⟩ ⟨z,hz⟩).map f
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist y z
  refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p,fun mem => ?_⟩
  have hit := p.mem_verts_toSubgraph.mp (Walk.adj_toSubgraph_iff_mem_edges.mpr mem).fst_mem
  have split : G.dist y z = G.dist y x + G.dist x z := by
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hit),
      ← length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hit),
      ← Walk.length_append]
    simp [hp]
  have := conn.pos_dist_of_ne ne
  omega

/-- A farthest external degree-two vertex would have to lead to a leaf.
    Otherwise both of its neighbors can reach the cycle without it, so
    deleting one incident edge does not separate its endpoints. -/
theorem external_leaf (h : mostafaProblemTwoEligible G) (core : Core G C)
    (onCycle : ∀ x, 3 ≤ G.degree x → x ∈ C)
    (no : ∀ i x, G.degree i = 2 → G.Adj i x → G.degree x = 1 → False)
    (hx : x ∉ C) : G.degree x = 1 := by
  have conn : G.Connected := h.2.1
  obtain ⟨⟨c,hc⟩⟩ := core.connected.nonempty
  let A := Cᶜ.filter fun u => G.degree u ≠ 1
  by_contra nx
  have mem : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx,nx⟩
  obtain ⟨u,hu,maximal⟩ := Finset.exists_max_image A (fun u => G.dist u c) ⟨x,mem⟩
  obtain ⟨out,nu⟩ := Finset.mem_filter.mp hu
  have away := Finset.mem_compl.mp out
  have deg : G.degree u = 2 := by
    have pos := UnicyclicCounts.Graph.degreePositive G h u
    have small := mt (onCycle u) away
    omega
  have near (a) (ha : G.Adj u a) : a ∈ C ∨ G.dist a c ≤ G.dist u c := by
    by_cases inside : a ∈ C
    · exact .inl inside
    exact .inr (maximal a (Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr inside,no u a deg ha⟩))
  have card : 1 < (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree,deg]; decide
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp card
  rw [mem_neighborFinset] at ha hb
  have au := avoid conn core away hc ha.ne' (near a ha) a
  have bu := avoid conn core away hc hb.ne' (near b hb) a
  have edge : (G.deleteEdges {s(u,a)}).Adj u b := by
    refine deleteEdges_adj.mpr ⟨hb,?_⟩
    simp [ne.symm,ha.ne]
  exact isBridge_iff.mp (core.bridge u a away ha)
    (edge.reachable.trans (bu.trans au.symm))

theorem few_external (h : mostafaProblemTwoEligible G) (core : Core G C)
    (low : ∀ x, G.degree x ≤ 3)
    (onCycle : ∀ x, 3 ≤ G.degree x → x ∈ C)
    (no : ∀ i x, G.degree i = 2 → G.Adj i x → G.degree x = 1 → False) :
    Cᶜ.card ≤ (C.filter fun x => 3 ≤ G.degree x).card := by
  have le : (∑ x ∈ C, G.degree x) ≤
      ∑ x ∈ C, (2 + if 3 ≤ G.degree x then 1 else 0 : ℕ) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := low x
    split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id] at le
  have co : (∑ x ∈ Cᶜ, G.degree x) = Cᶜ.card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ))
      (fun _ hx => external_leaf h core onCycle no (Finset.mem_compl.mp hx))]
    simp
  have all := Finset.sum_add_sum_compl C (fun x => G.degree x)
  rw [co,UnicyclicCounts.Graph.degreeSum G h] at all
  have eq : C.card + Cᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

end UnicyclicEdge

end

section
open SimpleGraph UnicyclicTransport UnicyclicEdge

namespace UnicyclicCycleSum

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {x y z : Fin n} {σ : Equiv.Perm (Fin n)}

theorem move_pair (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (hx : x ∈ C) (hy : y ∈ C) (z : Fin n) :
    pair G z x y = pair G (σ z) (σ x) (σ y) := by
  by_cases e : x = y ∨ x = z ∨ y = z
  · simp [pair, e]
  push Not at e
  rw [pair_eq_weight e.1 e.2.1 e.2.2,
      pair_eq_weight (σ.injective.ne e.1) (σ.injective.ne e.2.1) (σ.injective.ne e.2.2)]
  exact weight_eq conn cl h hx hy z

/-- The order chosen to orient the unordered pairs need not be preserved. -/
theorem inside_eq (conn : G.Connected) (cl : Closed G C)
    (h : Symmetry G C σ) (z : Fin n) :
    inside G z C = inside G (σ z) C := by
  have reindex (f g : Fin n → ℚ) (eq : ∀ a ∈ C, f a = g (σ a)) :
      ∑ a ∈ C, f a = ∑ b ∈ C, g b := by
    refine Finset.sum_bij' (fun a _ => σ a) (fun b _ => σ.symm b)
      (fun a ha => (h.mem _).mpr ha) (fun b hb => (h.inverse.mem _).mpr hb)
      (fun a _ => σ.symm_apply_apply a) (fun b _ => σ.apply_symm_apply b) eq
  unfold inside
  exact reindex _ _ fun _ hx => reindex _ _ fun _ hy => move_pair conn cl h hx hy z

end UnicyclicCycleSum

end
