import GammaCounting

section
/- Mostafa, arXiv:2612.25511v1, Section 4.2. The triangle has labels
   0,1,2. Its path runs from 2 to n-3, with leaves n-2 and n-1. -/
namespace UnicyclicCherry

open scoped Classical

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y :=
    (x.val + 1 = y.val ∧ y.val + 1 < n) ∨ (y.val + 1 = x.val ∧ x.val + 1 < n) ∨
    (x.val = 0 ∧ y.val = 2) ∨ (y.val = 0 ∧ x.val = 2) ∨
    (x.val + 2 = y.val ∧ y.val + 1 = n) ∨ (y.val + 2 = x.val ∧ x.val + 1 = n)
  symm := ⟨by intros; tauto⟩
  loopless := ⟨by intros; omega⟩

variable {n : ℕ}

theorem graph_adj (x y : Fin n) : (graph n).Adj x y ↔
    (x.val + 1 = y.val ∧ y.val + 1 < n) ∨ (y.val + 1 = x.val ∧ x.val + 1 < n) ∨
    (x.val = 0 ∧ y.val = 2) ∨ (y.val = 0 ∧ x.val = 2) ∨
    (x.val + 2 = y.val ∧ y.val + 1 = n) ∨ (y.val + 2 = x.val ∧ x.val + 1 = n) :=
  Iff.rfl

theorem connected (hn : 8 ≤ n) : (graph n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rintro ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi0 : i = 0
    · subst i
      exact SimpleGraph.Reachable.refl _
    let j := if i + 1 = n then i - 2 else i - 1
    have ji : j < i := by unfold j; split <;> omega
    have jn := lt_trans ji hi
    apply (ih j ji jn).trans
    apply SimpleGraph.Adj.reachable
    rw [graph_adj]
    dsimp [j]
    split <;> omega

theorem degree (hn : 8 ≤ n) (v : Fin n) :
    (graph n).degree v =
    if v.val = 2 ∨ v.val = n - 3 then 3 else if n - 2 ≤ v.val then 1 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h : v.val = 2 ∨ v.val = n - 3
  · rw [ite_eq_left h]
    rcases h with h|h
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨3, by omega⟩
      have adj : (graph n).neighborFinset v = {a, b, c} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, a, b, c]
        omega
      rw [adj]
      simp [a, b, c]
    · let a : Fin n := ⟨n-4, by omega⟩
      let b : Fin n := ⟨n-2, by omega⟩
      let c : Fin n := ⟨n-1, by omega⟩
      have adj : (graph n).neighborFinset v = {a, b, c} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, a, b, c]
        omega
      rw [adj]
      have ab : a ≠ b := by simp only [Ne, Fin.ext_iff, a, b]; omega
      have ac : a ≠ c := by simp only [Ne, Fin.ext_iff, a, c]; omega
      have bc : b ≠ c := by simp only [Ne, Fin.ext_iff, b, c]; omega
      simp [ab, ac, bc]
  rw [ite_eq_right h]
  by_cases leaf : n - 2 ≤ v.val
  · let a : Fin n := ⟨n-3, by omega⟩
    have adj : (graph n).neighborFinset v = {a} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_singleton,
        Fin.ext_iff, a]
      omega
    rw [ite_eq_left leaf, adj, Finset.card_singleton]
  rw [ite_eq_right leaf]
  by_cases hz : v.val = 0
  · let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨2, by omega⟩
    have adj : (graph n).neighborFinset v = {a, b} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, a, b]
      omega
    rw [adj]
    simp [a, b]
  · let a : Fin n := ⟨v.val-1, by omega⟩
    let b : Fin n := ⟨v.val+1, by omega⟩
    have adj : (graph n).neighborFinset v = {a, b} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, a, b]
      omega
    rw [adj]
    have ab : a ≠ b := by simp only [Ne, Fin.ext_iff, a, b]; omega
    simp [ab]

theorem degree_sum (hn : 8 ≤ n) :
    ∑ v : Fin n, (graph n).degree v = 2 * n := by
  let a : Fin n := ⟨2, by omega⟩
  let b : Fin n := ⟨n-3, by omega⟩
  let c : Fin n := ⟨n-2, by omega⟩
  let d : Fin n := ⟨n-1, by omega⟩
  have balance (v : Fin n) :
      (graph n).degree v + (if v = c then 1 else 0) + (if v = d then 1 else 0) =
      2 + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    rw [degree hn]
    simp only [Fin.ext_iff, a, b, c, d]
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => balance v)
  simp [Finset.sum_add_distrib] at hs
  omega

theorem edge_count (hn : 8 ≤ n) : Nat.card (graph n).edgeSet = n := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hs := (graph n).sum_degrees_eq_twice_card_edges
  rw [degree_sum hn] at hs
  omega

theorem eligible (hn : 8 ≤ n) : mostafaProblemTwoEligible (graph n) := by
  refine ⟨by omega, connected hn, edge_count hn, ⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
  rw [degree hn, degree hn]
  simp [show (0 : ℕ) ≠ n - 3 by omega, show ¬ n - 2 ≤ 0 by omega]

end UnicyclicCherry

end

section
open SimpleGraph

namespace UnicyclicCherry

variable {n : ℕ}

/-- Outside v every edge preserves the group. Neighbors of v in any
one group form a clique, so a shortest path cannot detour through v. -/
structure Separation (G : SimpleGraph (Fin n)) (v : Fin n) (side : Fin n → ℕ) : Prop where
  edge : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → side x = side y
  shortcut : ∀ x y, G.Adj v x → G.Adj v y → side x = side y → x = y ∨ G.Adj x y

variable {G : SimpleGraph (Fin n)} {v x y : Fin n} {side : Fin n → ℕ}

theorem Separation.avoids (cut : Separation G v side) (w : G.Walk x y)
    (h : v ∉ w.support) : side x = side y := by
  induction w with
  | nil => rfl
  | @cons x u y hu tail ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    have hn : u ≠ v := fun e => h.2 (e ▸ tail.start_mem_support)
    exact (cut.edge x u (Ne.symm h.1) hn hu).trans (ih h.2)

theorem Separation.no_detour (cut : Separation G v side) (w : G.Walk x y)
    (minimal : ∀ z : G.Walk x y, w.length ≤ z.length)
    (hp : w.IsPath) (hx : x ≠ v) (hy : y ≠ v) (hs : side x = side y) :
    v ∉ w.support := by
  induction w with
  | nil => simpa using Ne.symm hx
  | @cons x u y hxu tail ih =>
    have nd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at nd
    rw [Walk.support_cons,List.mem_cons,not_or]
    refine ⟨Ne.symm hx,?_⟩
    by_cases hu : u = v
    · subst u
      cases tail with
      | nil => exact (hy rfl).elim
      | @cons _ b _ hvb path =>
        have hno := (List.nodup_cons.mp nd.2).1
        have hb := cut.avoids path hno
        rcases cut.shortcut x b hxu.symm hvb (hs.trans hb.symm) with he | edge
        · subst b
          exact (nd.1 (by simp)).elim
        · have := minimal (.cons edge path)
          simp at this
    · apply ih _ (tail.isPath_def.mpr nd.2) hu hy ((cut.edge x u hx hu hxu).symm.trans hs)
      intro z
      simpa using minimal (.cons hxu z)

theorem Separation.geodesic (cut : Separation G v side) (w : G.Walk x y)
    (hw : w.length = G.dist x y) (hx : x ≠ v) (hy : y ≠ v) :
    v ∈ w.support ↔ side x ≠ side y := by
  constructor
  · exact fun h eq => cut.no_detour w (fun z => hw ▸ dist_le z)
      (w.isPath_of_length_eq_dist hw) hx hy eq h
  · exact fun h => by_contra fun hn => h (cut.avoids w hn)

def crossPairs (v : Fin n) (side : Fin n → ℕ) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)).filter
    fun p => side p.1 ≠ side p.2

theorem Separation.score (cut : Separation G v side) (conn : G.Connected) :
    mostafaProblemTwoBetweenness G v = ((crossPairs v side).card : ℚ) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  unfold mostafaProblemTwoBetweenness crossPairs
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_,_,hx,hy⟩ := Finset.mem_filter.mp hp
  let paths := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
  change ((paths.filter fun w => v ∈ w.support).card : ℚ) / paths.card =
    if side p.1 ≠ side p.2 then 1 else 0
  have iff (w : G.Walk p.1 p.2) (hw : w ∈ paths) :
      v ∈ w.support ↔ side p.1 ≠ side p.2 :=
    cut.geodesic w (mem_finsetWalkLength_iff.mp hw) hx hy
  by_cases h : side p.1 ≠ side p.2
  · have hall : paths.filter (fun w => v ∈ w.support) = paths :=
      Finset.filter_eq_self.mpr fun w hw => (iff w hw).mpr h
    obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist p.1 p.2
    have pos : 0 < (paths.card : ℚ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨w,mem_finsetWalkLength_iff.mpr hw⟩)
    rw [hall, div_self pos.ne', ite_eq_left h]
  · have hempty : paths.filter (fun w => v ∈ w.support) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hw,hv⟩ := Finset.mem_filter.mp hw
      exact h ((iff w hw).mp hv)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, ite_eq_right h]

open scoped Finset

theorem score_stem (hn : 8 ≤ n) (v : Fin n) (hv : 2 ≤ v.val) (hu : v.val < n - 3) :
    mostafaProblemTwoBetweenness (graph n) v =
    (v.val : ℚ) * ((n - 1 - v.val : ℕ) : ℚ) := by
  let s := fun x : Fin n => if x < v then 0 else 1
  have cut : Separation (graph n) v s := by
    constructor
    · intro x y hx hy h
      rw [graph_adj] at h
      unfold s
      split_ifs <;> omega
    · intro x y hx hy he
      rw [graph_adj] at hx hy ⊢
      unfold s at he
      split_ifs at he <;> omega
  have pairs : crossPairs v s = Finset.Iio v ×ˢ Finset.Ioi v := by
    ext ⟨x,y⟩
    simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_Iio, Finset.mem_Ioi, s]
    split_ifs <;> omega
  rw [cut.score (connected hn), pairs, Finset.card_product, Fin.card_Iio, Fin.card_Ioi,
    Nat.cast_mul]

theorem score_center (hn : 8 ≤ n) (v : Fin n) (hv : v.val = n - 3) :
    mostafaProblemTwoBetweenness (graph n) v = 2 * (n : ℚ) - 5 := by
  let s := fun x : Fin n => if x < v then 0 else x.val + 1
  have cut : Separation (graph n) v s := by
    constructor
    · intro x y hx hy h
      rw [graph_adj] at h
      unfold s
      split_ifs <;> omega
    · intro x y hx hy he
      rw [graph_adj] at hx hy ⊢
      unfold s at he
      split_ifs at he <;> omega
  let a : Fin n := ⟨n-2,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have pairs : crossPairs v s = insert (a,b) (Finset.Iio v ×ˢ Finset.Ioi v) := by
    ext ⟨x,y⟩
    simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Prod.mk.injEq, Finset.mem_product, Finset.mem_Iio, Finset.mem_Ioi, s, a, b,
      Fin.ext_iff, Fin.lt_def]
    split_ifs <;> omega
  have hab : (a,b) ∉ Finset.Iio v ×ˢ Finset.Ioi v := by
    simp only [Finset.mem_product, Finset.mem_Iio, Finset.mem_Ioi, a, b, Fin.lt_def]
    omega
  rw [cut.score (connected hn), pairs, Finset.card_insert_of_notMem hab, Finset.card_product,
    Fin.card_Iio, Fin.card_Ioi, hv, show n - 1 - (n-3) = 2 by omega]
  push_cast [Nat.cast_sub (show 3 ≤ n by omega)]
  ring

theorem score_triangle (hn : 8 ≤ n) (v : Fin n) (hv : v.val < 2) :
    mostafaProblemTwoBetweenness (graph n) v = 0 := by
  have cut : Separation (graph n) v (fun _ => 0) := by
    constructor
    · intros; rfl
    · intro x y hx hy _
      rw [graph_adj] at hx hy ⊢
      omega
  rw [cut.score (connected hn)]
  simp [crossPairs]

theorem scores (hn : 8 ≤ n) :
    (∀ v : Fin n, v.val ≤ 1 → mostafaProblemTwoBetweenness (graph n) v = 0) ∧
    (∀ i j : Fin n, 3 ≤ i.val → i.val < n - 3 → (j.val = 2 ∨ j.val = n - 3) →
      mostafaProblemTwoBetweenness (graph n) j < mostafaProblemTwoBetweenness (graph n) i) := by
  refine ⟨fun v h => score_triangle hn v (by omega), ?_⟩
  intro i j hi hu hj
  have h1 : (8 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (3 : ℚ) ≤ i.val := by exact_mod_cast hi
  have h3 : (i.val : ℚ) + 4 ≤ n := by
    exact_mod_cast (show i.val + 4 ≤ n by omega)
  have lo : 2 * (n : ℚ) - 5 < mostafaProblemTwoBetweenness (graph n) i := by
    rw [score_stem hn i (by omega) hu,
      Nat.cast_sub (show i.val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]
  rcases hj with hj | hj
  · refine lt_of_le_of_lt ?_ lo
    rw [score_stem hn j (by omega) (by omega), hj,
      Nat.cast_sub (show 2 ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
    linarith
  · rw [score_center hn j hj]
    exact lo

end UnicyclicCherry

end

section
/- Mostafa's triangle-cherry equality case. The first result does not
   require any particular numbering of the vertices or exact score values. -/
open scoped Classical
open UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicReduction

namespace UnicyclicCherryCounts

variable {n : ℕ} (G : SimpleGraph (Fin n)) (h : mostafaProblemTwoEligible G)

private theorem mixedZero (deg : ∀ v, G.degree v ≤ 3)
    (beats : ∀ i j, G.degree i = 2 → 0 < mostafaProblemTwoBetweenness G i →
      G.degree j = 3 → mostafaProblemTwoBetweenness G j < mostafaProblemTwoBetweenness G i)
    (i j : Fin n) :
    let r := vertex G h (scores G h)
    good (r i) (r j) = 0 ∧ tied (r i) (r j) = 0 := by
  let r := vertex G h (scores G h)
  have ordered (u v : Fin n) (nz : active (r u) * branch (r v) ≠ 0) :
      (r u).deg < (r v).deg ∧ (r v).score < (r u).score := by
    have ha : (r u).deg = 2 ∧ 0 < (r u).score := by
      by_contra no
      simp [active, no] at nz
    have hv : 3 ≤ (r v).deg := by
      by_contra no
      simp [branch, no] at nz
    have eq : G.degree v = 3 := by
      have le : 3 ≤ G.degree v := by exact_mod_cast (show 3 ≤ (G.degree v:ℤ) from hv)
      exact Nat.le_antisymm (deg v) le
    have hu : G.degree u = 2 := by exact_mod_cast (show (G.degree u:ℤ) = 2 from ha.1)
    exact ⟨by omega, beats u v hu ha.2 eq⟩
  change good (r i) (r j) = 0 ∧ tied (r i) (r j) = 0
  by_cases hz : mixed (r i) (r j) = 0
  · simp [good, tied, hz]
  have orient : ((r i).deg < (r j).deg ∧ (r j).score < (r i).score) ∨
      ((r j).deg < (r i).deg ∧ (r i).score < (r j).score) := by
    by_cases hd : active (r i) * branch (r j) = 0
    · right
      apply ordered
      unfold mixed cross at hz
      rw [hd, zero_add, mul_comm] at hz
      exact hz
    · exact Or.inl (ordered i j hd)
  unfold good tied concord
  grind

include h in
theorem of_classes (hn : 8 ≤ n) (deg : ∀ v, G.degree v ≤ 3)
    (card : (Finset.univ.filter fun v => G.degree v = 3).card = 2)
    (zeros : (Finset.univ.filter fun v => G.degree v = 2 ∧
      mostafaProblemTwoBetweenness G v = 0).card = 2)
    (beats : ∀ i j, G.degree i = 2 → 0 < mostafaProblemTwoBetweenness G i →
      G.degree j = 3 → mostafaProblemTwoBetweenness G j < mostafaProblemTwoBetweenness G i) :
    mostafaProblemTwoPairCounts G = (2*n-4, 2*n-12) := by
  let s := scores G h
  let r := rows G h s
  have len : r.length = n := length_rows G h s
  have k : total branch r = 2 := by
    have eq : total branch r =
        ((Finset.univ.filter fun v => G.degree v = 3).card:ℤ) := by
      unfold r rows
      rw [finTotal, ← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro i _
      have hi := deg i
      have iff : 3 ≤ (G.degree i:ℤ) ↔ G.degree i = 3 := by omega
      simp only [branch, vertex, iff]
    rw [eq, card]
    rfl
  have nohigh : total high r = 0 := by
    unfold r rows
    rw [finTotal]
    apply Finset.sum_eq_zero
    intro i _
    have hi := deg i
    have lt : ¬ 4 ≤ (G.degree i:ℤ) := by omega
    unfold high
    split
    · rename_i ge
      exact False.elim (lt ge)
    · rfl
  have z : total zero r = 2 := by
    change total zero (rows G h s) = 2
    rw [zeroCard, zeros]
    rfl
  have b : pairs good r = 0 := by
    unfold r rows
    rw [finPairs]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact (mixedZero G h deg beats i j).1
    · rfl
  have e : pairs tied r = 0 := by
    unfold r rows
    rw [finPairs]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact (mixedZero G h deg beats i j).2
    · rfl
  have c := pairReduction r (by omega) (by omega) (by omega) (totalDegree G h s)
  obtain ⟨ex, hs, hd⟩ := c.subExact nohigh
  have vertices := c.vertices
  obtain ⟨cc, dd⟩ := exactPairs G h s
  change cPairs r = _ at cc
  change dPairs r = _ at dd
  have ceq : pairs concord r = cPairs r := by
    unfold cPairs
    congr 1
    funext x y
    exact (productSigns x y).1
  have deq : pairs discord r = dPairs r := by
    unfold dPairs
    congr 1
    funext x y
    exact (productSigns x y).2
  rw [k,z,b,e] at hs
  rw [k,b,e] at hd
  ext <;> simp only <;> omega

open UnicyclicCherry

/-- The only score requirements left for Mostafa's labeled graph. -/
def CherryScores (n : ℕ) : Prop :=
  (∀ v : Fin n, v.val ≤ 1 → mostafaProblemTwoBetweenness (graph n) v = 0) ∧
  (∀ i j : Fin n, 3 ≤ i.val → i.val < n - 3 →
    (j.val = 2 ∨ j.val = n - 3) →
    mostafaProblemTwoBetweenness (graph n) j < mostafaProblemTwoBetweenness (graph n) i)

theorem counts (hn : 8 ≤ n) (sc : CherryScores n) :
    mostafaProblemTwoPairCounts (graph n) = (2*n-4, 2*n-12) := by
  apply of_classes (graph n) (eligible hn) hn
  · intro v
    rw [degree hn]
    split_ifs <;> omega
  · let x : Fin n := ⟨2, by omega⟩
    let y : Fin n := ⟨n-3, by omega⟩
    have neq : x ≠ y := by simp only [ne_eq, Fin.ext_iff, x, y]; omega
    have eq : (Finset.univ.filter fun v => (graph n).degree v = 3) = {x,y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, degree hn]
      simp only [Fin.ext_iff, x, y]
      split_ifs <;> omega
    rw [eq]
    simp [neq]
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have neq : x ≠ y := by simp [Fin.ext_iff, x, y]
    have le : ({x,y} : Finset (Fin n)) ⊆ (Finset.univ.filter fun v =>
        (graph n).degree v = 2 ∧ mostafaProblemTwoBetweenness (graph n) v = 0) := by
      intro v hv
      have small : v.val ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Fin.ext_iff, x, y] at hv
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, sc.1 v small⟩
      rw [degree hn]
      split_ifs <;> omega
    exact Nat.le_antisymm (zero_score_card (graph n) (eligible hn))
      (by simpa [neq] using Finset.card_le_card le)
  · intro i j hi hp hj
    have large : 1 < i.val := by
      by_contra! small
      exact hp.ne' (sc.1 i small)
    rw [degree hn] at hi hj
    apply sc.2 i j <;> split_ifs at hi hj <;> omega

theorem attained (hn : 8 ≤ n) (sc : CherryScores n) : UnicyclicMinimum.AttainedAt n :=
  UnicyclicMinimum.attained_of_counts hn (graph n) (eligible hn) (counts hn sc)

theorem witness (n : ℕ) (hn : 8 ≤ n) :
    ∃ G : SimpleGraph (Fin n), mostafaProblemTwoEligible G ∧
      mostafaProblemTwoPairCounts G = (2*n-4, 2*n-12) :=
  ⟨graph n, eligible hn, counts hn (UnicyclicCherry.scores hn)⟩

theorem attains (hn : 8 ≤ n) : UnicyclicMinimum.AttainedAt n :=
  attained hn (UnicyclicCherry.scores hn)

end UnicyclicCherryCounts

end

section
/- Only the asymptotic value is needed in the frozen question.
   The lower estimate 2/n avoids all finite-order equality issues. -/
open scoped Classical Topology
open Filter UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicReduction UnicyclicMinimum

namespace UnicyclicAsymptotic

variable {n k d h a z b e S D : ℤ}

/-- A vertex of degree at least four forces a stronger surplus. -/
theorem highSurplus (c : Counts n k d h a z b e S D) (hh : 1 ≤ h) :
    n - 1 + (k - 1)^2 ≤ S := by
  have hk := c.branches
  have dh := c.excess
  have pos := c.nonneg
  have m := c.vertices
  have s := c.surplus
  have pa := mul_nonneg (show 0 ≤ d-1 by omega) pos.1
  have pz := mul_nonneg pos.2.1 (show 0 ≤ k-1 by omega)
  have pd := mul_nonneg (show 0 ≤ d-h by omega) (show 0 ≤ k-1 by omega)
  have ph := mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ h-1 by omega)
  nlinarith [pos.2.2.1, pos.2.2.2.1]

/-- The sole remaining estimate involves only one to three cubic vertices.
    In this regime S = k² + kz + 2b + e. -/
def Local (k h z b e : ℤ) : Prop :=
  h = 0 → k ≤ 3 → k * (4-k) ≤ 2*b + e + k*z

theorem fourPerBranch (c : Counts n k d h a z b e S D) (hn : 9 ≤ n)
    (geo : Local k h z b e) : 4*k ≤ S := by
  by_cases hk : 4 ≤ k
  · exact (mul_le_mul_of_nonneg_right hk (by omega)).trans (crude c).1
  by_cases hh : h = 0
  · obtain ⟨_,eq,_⟩ := c.subExact hh
    nlinarith [geo hh (by omega)]
  have high := c.high
  have lo := highSurplus c (by omega)
  have low := c.branches
  have split : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases split with rfl|rfl|rfl <;> norm_num at lo <;> omega

theorem productBound {C : ℤ} (c : Counts n k d h a z b e (C-D) D)
    (hn : 9 ≤ n) (geo : Local k h z b e) : 2*(C+D) ≤ n*(C-D) := by
  have s := fourPerBranch c hn geo
  have p := mul_le_mul_of_nonneg_left s (show 0 ≤ n-2 by omega)
  have q := mul_le_mul_of_nonneg_left (show n-2*k ≤ n-2 by
    have := c.branches; omega) (show 0 ≤ k by have := c.branches; omega)
  nlinarith [(crude c).2]

/-- The six numerical obligations include (1,1) to avoid assuming a
    separate geometric exclusion. Cases (2,2), (3,1), (3,2) need none. -/
theorem local_of_cases (hk : 1 ≤ k) (hz : 0 ≤ z) (hb : 0 ≤ b) (he : 0 ≤ e)
    (cases : h = 0 →
      (k = 1 → z = 0 → 3 ≤ 2*b+e) ∧
      (k = 1 → z = 1 → 2 ≤ 2*b+e) ∧
      (k = 1 → z = 2 → 1 ≤ 2*b+e) ∧
      (k = 2 → z = 0 → 4 ≤ 2*b+e) ∧
      (k = 2 → z = 1 → 2 ≤ 2*b+e) ∧
      (k = 3 → z = 0 → 3 ≤ 2*b+e)) : Local k h z b e := by
  intro hh small
  have needed := cases hh
  have split : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases split with rfl|rfl|rfl <;> omega

section Graphs

variable {m : ℕ} (G : SimpleGraph (Fin m))

def ComparisonsAt (eligible : mostafaProblemTwoEligible G) : Prop :=
  let r := rows G eligible (scores G eligible)
  Local (total branch r) (total high r) (total zero r) (pairs good r) (pairs tied r)

theorem graphBound (hm : 9 ≤ m) (eligible : mostafaProblemTwoEligible G)
    (geo : ComparisonsAt G eligible) :
    let p := mostafaProblemTwoPairCounts G
    0 < p.1 + p.2 ∧ 2 / (m:ℚ) ≤ gamma p := by
  let sc := scores G eligible
  let r := rows G eligible sc
  have s := totalDegree G eligible sc
  have c := pairReduction r (by rw [length_rows]; omega)
    (hasBranch r (distinctDegrees G eligible sc) s)
    (zeroBound G eligible sc (zero_score_card G eligible)) s
  have hm' : (9:ℤ) ≤ r.length := by rw [length_rows]; omega
  have prod := productBound c hm' geo
  have k := c.branches
  have pos := fourPerBranch c hm' geo
  have din := c.nonneg.2.2.2.2
  have ceq : pairs concord r = cPairs r := by
    unfold cPairs
    congr 1
    funext x y
    exact (productSigns x y).1
  have deq : pairs discord r = dPairs r := by
    unfold dPairs
    congr 1
    funext x y
    exact (productSigns x y).2
  obtain ⟨cc, dd⟩ := exactPairs G eligible sc
  rw [ceq, deq, cc, dd, length_rows] at prod
  rw [ceq, deq, cc, dd] at pos
  have pd : 0 < (mostafaProblemTwoPairCounts G).1 + (mostafaProblemTwoPairCounts G).2 :=
    by omega
  refine ⟨pd, ?_⟩
  dsimp only [gamma]
  have den : (0:ℚ) < ((mostafaProblemTwoPairCounts G).1:ℚ) +
      (mostafaProblemTwoPairCounts G).2 := by exact_mod_cast pd
  have pm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_div_iff₀ pm den).mpr
  rw [mul_comm _ (m:ℚ)]
  exact_mod_cast prod

end Graphs

theorem sandwich {m : ℕ} (hm : 9 ≤ m)
    (geo : ∀ G : SimpleGraph (Fin m), ∀ h : mostafaProblemTwoEligible G, ComparisonsAt G h) :
    2 / (m:ℝ) ≤ mostafaProblemTwoMinimum m ∧
    mostafaProblemTwoMinimum m ≤ 2 / ((m:ℝ)-4) := by
  let values : Set ℝ := {x | ∃ G : SimpleGraph (Fin m), mostafaProblemTwoEligible G ∧
    0 < (mostafaProblemTwoPairCounts G).1 + (mostafaProblemTwoPairCounts G).2 ∧
    x = (gamma (mostafaProblemTwoPairCounts G) : ℝ)}
  obtain ⟨W,hw,wp,we⟩ := UnicyclicCherryCounts.attains (n := m) (by omega)
  have mem : 2 / ((m:ℝ)-4) ∈ values := by
    refine ⟨W,hw,wp,?_⟩
    rw [we]
    push_cast
    rfl
  have low : ∀ x ∈ values, 2 / (m:ℝ) ≤ x := by
    rintro x ⟨G,h,_,rfl⟩
    have q := (Rat.cast_le (K := ℝ)).mpr (graphBound G hm h (geo G h)).2
    push_cast at q
    exact q
  exact ⟨le_csInf (s := values) ⟨_,mem⟩ low, csInf_le ⟨_,low⟩ mem⟩

/-- Any fixed starting order suffices. The extremal family, the high-degree
    cases and graphs with at least four branches need no further hypotheses. -/
theorem target (N : ℕ)
    (eventual : ∀ m : ℕ, N ≤ m → ∀ G : SimpleGraph (Fin m),
      ∀ h : mostafaProblemTwoEligible G, ComparisonsAt G h) : (
    Filter.liminf (fun k : ℕ => ((k + 4 : ℕ) : ℝ) * mostafaProblemTwoMinimum (k + 4)) Filter.atTop = 2) := by
  have hu : Tendsto (fun t : ℕ => (2:ℝ) + 8 / (t:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ)) (f := (atTop : Filter ℕ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ))
  have limit : Tendsto (fun t : ℕ => ((t+4 : ℕ):ℝ)*mostafaProblemTwoMinimum (t+4))
      atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop (N+9)] with t ht
      have lo := (sandwich (m := t+4) (by omega) (eventual _ (by omega))).1
      exact (div_le_iff₀' (by positivity)).mp lo
    · filter_upwards [eventually_ge_atTop (N+9)] with t ht
      have hi := (sandwich (m := t+4) (by omega) (eventual _ (by omega))).2
      apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      push_cast
      rw [add_sub_cancel_right]
      have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      apply le_of_eq
      field_simp
      ring
  exact limit.liminf_eq

end UnicyclicAsymptotic

end
