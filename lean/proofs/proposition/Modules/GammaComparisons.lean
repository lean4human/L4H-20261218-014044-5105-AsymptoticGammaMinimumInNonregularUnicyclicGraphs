import GammaWeights
import GammaExtremal

section
/- Translate individual score inequalities into the count inequality of
   Asymptotic.lean. Ordered witnesses always list the degree-two vertex
   first. The two strict pairs may share either endpoint. -/
noncomputable section
open scoped Classical
open UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicReduction UnicyclicAsymptotic

namespace UnicyclicCompare

private def point (x y : Vertex) : ℤ :=
  active x * branch y * (2 * concord x y + if x.score = y.score then 1 else 0)

private theorem nonneg (x y : Vertex) : 0 ≤ point x y := by
  unfold point active branch concord
  split_ifs <;> decide

private theorem diag (x : Vertex) : point x x = 0 := by
  have h : active x * branch x = 0 := by unfold active branch; grind
  simp [point, h]

private theorem offDiag (x y : Vertex) :
    point x y + point y x = 2 * good x y + tied x y := by
  have eq : concord y x = concord x y := by simp only [concord, or_comm]
  unfold point good tied mixed cross
  rw [eq]
  by_cases h : x.score = y.score
  · simp only [h, ↓reduceIte]
    ring
  · simp only [h, Ne.symm h, ↓reduceIte]
    ring

variable {n : ℕ}

private theorem orderedSum (r : Fin n → Vertex) :
    (∑ i, ∑ j, point (r i) (r j)) =
      2 * pairs good ((List.finRange n).map r) + pairs tied ((List.finRange n).map r) := by
  let f (i j : Fin n) := if i < j then point (r i) (r j) else 0
  let g (i j : Fin n) := if i < j then point (r j) (r i) else 0
  have divide (i j : Fin n) : point (r i) (r j) = f i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,g,h,not_lt_of_ge h.le]
    · subst j
      simp [f,g,diag]
    · simp [f,g,h,not_lt_of_ge h.le]
  have swap : (∑ i, ∑ j, g j i) = ∑ j, ∑ i, g j i := Finset.sum_comm
  rw [finPairs,finPairs]
  simp_rw [divide]
  simp only [Finset.sum_add_distrib]
  rw [swap, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simpa [f,g,h] using offDiag (r i) (r j)
  · simp [f,g,h]

variable (G : SimpleGraph (Fin n)) (h : mostafaProblemTwoEligible G)

def branches (eligible : mostafaProblemTwoEligible G) :=
  total branch (rows G eligible (scores G eligible))

def zeros (eligible : mostafaProblemTwoEligible G) :=
  total zero (rows G eligible (scores G eligible))

def amount (eligible : mostafaProblemTwoEligible G) :=
  let r := rows G eligible (scores G eligible)
  2 * pairs good r + pairs tied r

def PositiveTwo (i : Fin n) : Prop :=
  G.degree i = 2 ∧ 0 < mostafaProblemTwoBetweenness G i

def WeakAt (i : Fin n) : Prop :=
  PositiveTwo G i ∧ ∀ j, 3 ≤ G.degree j →
    mostafaProblemTwoBetweenness G i ≤ mostafaProblemTwoBetweenness G j

def StrictAt (i : Fin n) : Prop :=
  PositiveTwo G i ∧ ∀ j, 3 ≤ G.degree j →
    mostafaProblemTwoBetweenness G i < mostafaProblemTwoBetweenness G j

def StrictPair (i j : Fin n) : Prop :=
  PositiveTwo G i ∧ 3 ≤ G.degree j ∧
    mostafaProblemTwoBetweenness G i < mostafaProblemTwoBetweenness G j

def WeakPair (i j : Fin n) : Prop :=
  PositiveTwo G i ∧ 3 ≤ G.degree j ∧
    mostafaProblemTwoBetweenness G i ≤ mostafaProblemTwoBetweenness G j

private def weight (eligible : mostafaProblemTwoEligible G) (i j : Fin n) :=
  point (vertex G eligible (scores G eligible) i) (vertex G eligible (scores G eligible) j)

private theorem strictWeight {i j : Fin n} (p : StrictPair G i j) :
    weight G h i j = 2 := by
  obtain ⟨⟨d,pos⟩,br,lt⟩ := p
  have le : 3 ≤ (G.degree j:ℤ) := by exact_mod_cast br
  have dl : (2:ℤ) < G.degree j := by omega
  simp [weight, point, vertex, active, branch, concord, d, pos, le, dl, lt, lt.ne]

private theorem weakWeight {i j : Fin n} (p : WeakPair G i j) :
    1 ≤ weight G h i j := by
  have br := p.2.1
  rcases p.2.2.lt_or_eq with lt|eq
  · rw [strictWeight G h ⟨p.1, br, lt⟩]; decide
  · have le : 3 ≤ (G.degree j:ℤ) := by exact_mod_cast br
    have pos := p.1.2
    rw [eq] at pos
    simp [weight, point, vertex, active, branch, concord, p.1.1, eq, pos, le]

private theorem sumWeight : (∑ i, ∑ j, weight G h i j) = amount G h :=
  orderedSum (vertex G h (scores G h))

private theorem rowBound (i : Fin n) (q : ℤ)
    (lower : ∀ j, 3 ≤ G.degree j → q ≤ weight G h i j) :
    q * branches G h ≤ amount G h := by
  unfold branches rows
  rw [finTotal, Finset.mul_sum, ← sumWeight]
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => ∑ j, weight G h i j)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => nonneg _ _)) (Finset.mem_univ i))
  refine Finset.sum_le_sum fun j _ => ?_
  unfold branch
  split
  · rename_i hj
    rw [mul_one]
    exact lower j (by exact_mod_cast (show 3 ≤ (G.degree j:ℤ) from hj))
  · rw [mul_zero]
    exact nonneg _ _

/-- A single positive degree-two vertex weakly below every branch gives k. -/
theorem weakRow (i : Fin n) (p : WeakAt G i) : branches G h ≤ amount G h := by
  simpa using rowBound G h i 1 (fun j hj => weakWeight G h ⟨p.1,hj,p.2 j hj⟩)

/-- If all k comparisons are strict their contribution is 2k. -/
theorem strictRow (i : Fin n) (p : StrictAt G i) : 2*branches G h ≤ amount G h :=
  rowBound G h i 2 (fun j hj => (strictWeight G h ⟨p.1,hj,p.2 j hj⟩).ge)

include h in
theorem pendantWeak {i x : Fin n} (hi : G.degree i = 2) (ix : G.Adj i x)
    (hx : G.degree x = 1) : WeakAt G i := by
  have eq := UnicyclicPendant.pendant h.2.1 hi ix hx
  have hn : (4:ℚ) ≤ n := by exact_mod_cast (show 4 ≤ n from h.1)
  refine ⟨⟨hi, by linarith⟩, ?_⟩
  intro j hj
  rw [eq]
  exact UnicyclicPendant.branch_lower h.2.1 h.2.2.1 hj

include h in
theorem pendantStrict {i x : Fin n} (hi : G.degree i = 2) (ix : G.Adj i x)
    (hx : G.degree x = 1) (off : ∀ j, 3 ≤ G.degree j →
      ¬ ∃ a b, G.Adj j a ∧ G.Adj j b ∧ G.Adj a b) : StrictAt G i := by
  refine ⟨(pendantWeak G h hi ix hx).1, ?_⟩
  intro j hj
  rw [UnicyclicPendant.pendant h.2.1 hi ix hx]
  exact UnicyclicPendant.branch_strict h.2.1 h.2.2.1 hj (off j hj)

/-- A set of strict comparisons need not be a matching. -/
theorem strictSet (P : Finset (Fin n × Fin n))
    (valid : ∀ p ∈ P, StrictPair G p.1 p.2) :
    2*(P.card:ℤ) ≤ amount G h := by
  let w (p : Fin n × Fin n) := weight G h p.1 p.2
  calc
    2*(P.card:ℤ) = ∑ p ∈ P, w p := by
      rw [Finset.sum_congr rfl (g := fun _ => (2:ℤ)) (fun p hp => strictWeight G h (valid p hp))]
      simp [mul_comm]
    _ ≤ ∑ p, w p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => nonneg _ _)
    _ = amount G h := by rw [Fintype.sum_prod_type]; exact sumWeight G h

theorem twoStrict {i j u v : Fin n} (p : StrictPair G i j) (q : StrictPair G u v)
    (different : (i,j) ≠ (u,v)) : 4 ≤ amount G h := by
  have w := strictSet G h {(i,j),(u,v)} (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact p
    · exact q)
  simpa [different] using w

theorem weakSet (P : Finset (Fin n × Fin n))
    (valid : ∀ p ∈ P, WeakPair G p.1 p.2) :
    (P.card:ℤ) ≤ amount G h := by
  let w (p : Fin n × Fin n) := weight G h p.1 p.2
  calc
    (P.card:ℤ) = ∑ _p ∈ P, (1:ℤ) := by simp
    _ ≤ ∑ p ∈ P, w p := Finset.sum_le_sum (fun p hp => weakWeight G h (valid p hp))
    _ ≤ ∑ p, w p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => nonneg _ _)
    _ = amount G h := by rw [Fintype.sum_prod_type]; exact sumWeight G h

theorem threeWeakLocal (hk : branches G h = 3)
    {i j u v s t : Fin n} (p : WeakPair G i j) (q : WeakPair G u v)
    (r : WeakPair G s t) (pq : (i,j) ≠ (u,v)) (pr : (i,j) ≠ (s,t))
    (qr : (u,v) ≠ (s,t)) : ComparisonsAt G h := by
  have w := weakSet G h {(i,j),(u,v),(s,t)} (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact p
    · exact q
    · exact r)
  have lower : 3 ≤ amount G h := by simpa [pq,pr,qr] using w
  have zpos : 0 ≤ zeros G h := by unfold zeros; rw [zeroCard]; positivity
  intro _ _
  change branches G h * (4 - branches G h) ≤ amount G h + branches G h * zeros G h
  rw [hk]
  omega

/-- Only a few pointwise alternatives are needed on subcubic graphs.
    In order, these cover automatic cases, a weak pendant comparison,
    a strict pendant comparison, and two distinct strict cycle comparisons. -/
def Witnesses (eligible : mostafaProblemTwoEligible G) : Prop :=
  let r := rows G eligible (scores G eligible)
  let k := branches G eligible
  let z := zeros G eligible
  total high r = 0 → k ≤ 3 →
    4 ≤ k+z ∨
    (3 ≤ k+z ∧ ∃ i, WeakAt G i) ∨
    (2 ≤ k+z ∧ ∃ i, StrictAt G i) ∨
    ∃ i j u v, StrictPair G i j ∧ StrictPair G u v ∧ (i,j) ≠ (u,v)

theorem compare (w : Witnesses G h) : ComparisonsAt G h := by
  have kpos : 1 ≤ branches G h := hasBranch _ (distinctDegrees G h (scores G h))
    (totalDegree G h (scores G h))
  have zpos : 0 ≤ zeros G h := by
    unfold zeros
    rw [zeroCard]
    positivity
  have base : 0 ≤ amount G h := by
    rw [← sumWeight]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => nonneg _ _))
  intro low small
  change branches G h * (4 - branches G h) ≤ amount G h + branches G h * zeros G h
  rcases w low small with auto|⟨gap,i,p⟩|⟨gap,i,p⟩|⟨i,j,u,v,p,q,ne⟩
  · nlinarith [mul_nonneg (show 0 ≤ branches G h by omega)
      (show 0 ≤ branches G h + zeros G h - 4 by omega)]
  · have add := weakRow G h i p
    nlinarith [mul_nonneg (show 0 ≤ branches G h by omega)
      (show 0 ≤ branches G h + zeros G h - 3 by omega)]
  · have add := strictRow G h i p
    nlinarith [mul_nonneg (show 0 ≤ branches G h by omega)
      (show 0 ≤ branches G h + zeros G h - 2 by omega)]
  · have add := twoStrict G h p q ne
    nlinarith [sq_nonneg (branches G h - 2), mul_nonneg (show 0 ≤ branches G h by omega) zpos]

end UnicyclicCompare

end

end

section
open scoped Classical
open SimpleGraph UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicCore UnicyclicCompare UnicyclicReduction UnicyclicAsymptotic

namespace UnicyclicCases

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

noncomputable def roots (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :=
  C.filter fun x => 3 ≤ G.degree x

theorem count (h : mostafaProblemTwoEligible G) :
    branches G h = ((Finset.univ.filter fun v => 3 ≤ G.degree v).card : ℤ) := by
  rw [branches, rows, finTotal, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [branch, vertex, show 3 ≤ (G.degree i : ℤ) ↔ 3 ≤ G.degree i by omega]

theorem subcubic (h : mostafaProblemTwoEligible G)
    (low : total high (rows G h (scores G h)) = 0) : ∀ x, G.degree x ≤ 3 := by
  rw [rows, finTotal] at low
  intro x
  by_contra! hx
  have lower := Finset.single_le_sum (f := fun i => high (vertex G h (scores G h) i))
    (fun _ _ => by unfold high; split <;> decide) (Finset.mem_univ x)
  rw [low] at lower
  simp [high, vertex, show 4 ≤ (G.degree x : ℤ) by omega] at lower

theorem roots_le (h : mostafaProblemTwoEligible G) :
    ((roots G C).card : ℤ) ≤ branches G h := by
  rw [count]
  exact_mod_cast Finset.card_le_card (show roots G C ⊆
    Finset.univ.filter fun v => 3 ≤ G.degree v from
      fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)

theorem all_on (h : mostafaProblemTwoEligible G)
    (eq : ((roots G C).card : ℤ) = branches G h) : ∀ x, 3 ≤ G.degree x → x ∈ C := by
  rw [count] at eq
  have same : roots G C = Finset.univ.filter fun v => 3 ≤ G.degree v :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (by omega)
  intro x hx
  have hw : x ∈ roots G C := same.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  exact (Finset.mem_filter.mp hw).1

theorem neighbors (core : Core G C) {x : Fin n} (hx : x ∈ C) :
    ∃ v w, v ∈ C ∧ w ∈ C ∧ G.Adj x v ∧ G.Adj x w ∧ v ≠ w := by
  obtain ⟨v,w,ne,eq⟩ := Finset.card_eq_two.mp (core.two x hx)
  have a := Finset.mem_filter.mp (show v ∈ C.filter (G.Adj x) by simp [eq])
  have b := Finset.mem_filter.mp (show w ∈ C.filter (G.Adj x) by simp [eq])
  exact ⟨v,w,a.1,b.1,a.2,b.2,ne⟩

theorem two (core : Core G C) {x : Fin n} (hx : x ∈ C) (no : x ∉ roots G C) :
    G.degree x = 2 := by
  have upper : ¬ 3 ≤ G.degree x := fun e => no (Finset.mem_filter.mpr ⟨hx,e⟩)
  have lower : 2 ≤ G.degree x := by
    rw [← core.two x hx, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun _ h => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h).2
  omega

theorem zero_one (h : mostafaProblemTwoEligible G) {x : Fin n}
    (hx : G.degree x = 2) (ex : mostafaProblemTwoBetweenness G x = 0) :
    1 ≤ zeros G h := by
  rw [zeros,zeroCard]
  have t := Finset.card_pos.mpr (show (Finset.univ.filter fun v => G.degree v = 2 ∧
      mostafaProblemTwoBetweenness G v = 0).Nonempty from
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ex⟩⟩)
  omega

theorem zero_two (h : mostafaProblemTwoEligible G) {x y : Fin n} (ne : x ≠ y)
    (hx : G.degree x = 2) (ex : mostafaProblemTwoBetweenness G x = 0)
    (hy : G.degree y = 2) (ey : mostafaProblemTwoBetweenness G y = 0) :
    2 ≤ zeros G h := by
  rw [zeros,zeroCard]
  have t := Finset.card_le_card (show ({x,y} : Finset (Fin n)) ⊆
      Finset.univ.filter fun v => G.degree v = 2 ∧ mostafaProblemTwoBetweenness G v = 0 by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp_all)
  simp [ne] at t
  omega

theorem amount_pos (h : mostafaProblemTwoEligible G) : 0 ≤ amount G h := by
  simpa using weakSet G h ∅ (by simp)

theorem one_strict (h : mostafaProblemTwoEligible G) {i r : Fin n}
    (p : StrictPair G i r) : 2 ≤ amount G h := by
  simpa using strictSet G h {(i,r)} (by simpa)

end UnicyclicCases

end

section
open scoped Classical
open SimpleGraph UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicCore UnicyclicCompare UnicyclicReduction UnicyclicAsymptotic

namespace UnicyclicCases

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {x y r t : Fin n}

def Better (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (x r : Fin n) : Prop :=
  x ∈ C ∧ G.degree x = 2 ∧ r ∈ roots G C ∧
    mostafaProblemTwoBetweenness G x < mostafaProblemTwoBetweenness G r

def ShortChoice (G : SimpleGraph (Fin n)) (h : mostafaProblemTwoEligible G)
    (C : Finset (Fin n)) : Prop :=
  ((roots G C).card : ℤ) = branches G h → C.card ≤ 3 → ∃ i, WeakAt G i

theorem nonpositive (core : Core G C) (hx : x ∈ C)
    (ex : mostafaProblemTwoBetweenness G x = 0) : C.card = 3 := by
  obtain ⟨v,w,hv,hw,e,f,ne⟩ := neighbors core hx
  have vw : G.Adj v w := by
    by_contra no
    exact (UnicyclicGeodesic.score_pos G x e f ne no).ne' ex
  exact core.triangle_card hx hv hw e vw f.symm

theorem classify (core : Core G C) (p : Better G C x r) :
    StrictPair G x r ∨ (mostafaProblemTwoBetweenness G x = 0 ∧ C.card = 3) := by
  rcases (scoreNonneg G x).lt_or_eq with pos|eq
  · exact .inl ⟨⟨p.2.1,pos⟩,(Finset.mem_filter.mp p.2.2.1).2,p.2.2.2⟩
  · exact .inr ⟨eq.symm,nonpositive core p.1 eq.symm⟩

theorem two_edges (h : mostafaProblemTwoEligible G) (core : Core G C)
    (choice : ShortChoice G h C) (p : Better G C x r) (q : Better G C y t)
    (ne : (x,r) ≠ (y,t)) :
    branches G h * (4 - branches G h) ≤ amount G h + branches G h * zeros G h := by
  have rz := roots_le (C := C) h
  have rp : 0 < (roots G C).card := Finset.card_pos.mpr ⟨r,p.2.2.1⟩
  have kz : 1 ≤ branches G h := by omega
  have zero : 0 ≤ zeros G h := by unfold zeros; rw [zeroCard]; positivity
  have ap := amount_pos h
  have one (a : 1 ≤ zeros G h) (b : 2 ≤ amount G h) :
      branches G h * (4 - branches G h) ≤ amount G h + branches G h * zeros G h := by
    have mul := mul_le_mul_of_nonneg_left a (show 0 ≤ branches G h by omega)
    nlinarith [Int.mul_nonneg (show 0 ≤ branches G h - 1 by omega)
      (show 0 ≤ branches G h - 1 by omega),
      show 0 ≤ (branches G h - 1) * (branches G h - 2) by
        by_cases k : branches G h = 1
        · simp [k]
        · exact mul_nonneg (by omega) (by omega)]
  rcases classify core p with sp|⟨px,small⟩ <;> rcases classify core q with sq|⟨qy,_⟩
  · have b := twoStrict G h sp sq ne
    nlinarith [sq_nonneg (branches G h - 2), mul_nonneg (show 0 ≤ branches G h by omega) zero]
  · exact one (zero_one h q.2.1 qy) (one_strict h sp)
  · exact one (zero_one h p.2.1 px) (one_strict h sq)
  · have zs : 1 ≤ zeros G h := zero_one h p.2.1 px
    have alt : 3 ≤ branches G h + zeros G h ∧
        (branches G h + zeros G h < 4 → ((roots G C).card : ℤ) = branches G h) := by
      by_cases same : x = y
      · have rt : r ≠ t := fun e => ne (Prod.ext same e)
        have lower := Finset.card_le_card (show ({r,t} : Finset (Fin n)) ⊆ roots G C by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl|rfl
          · exact p.2.2.1
          · exact q.2.2.1)
        simp [rt] at lower
        omega
      · have zz := zero_two h same p.2.1 px q.2.1 qy
        omega
    by_cases easy : 4 ≤ branches G h + zeros G h
    · nlinarith [mul_nonneg (show 0 ≤ branches G h by omega)
        (show 0 ≤ branches G h + zeros G h - 4 by omega)]
    obtain ⟨i,weak⟩ := choice (alt.2 (by omega)) small.le
    have a := weakRow G h i weak
    nlinarith [mul_nonneg (show 0 ≤ branches G h by omega)
      (show 0 ≤ branches G h + zeros G h - 3 by omega)]

end UnicyclicCases

end

section
open SimpleGraph UnicyclicCore UnicyclicCompare UnicyclicAsymptotic
open scoped Classical

namespace UnicyclicCases

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {r t : Fin n} {s : Fin n → ℕ}

def Enough (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (s : Fin n → ℕ) :=
  ∀ {r v w}, r ∈ roots G C → v ∈ C → w ∈ C → G.Adj r v → G.Adj r w →
    v ≠ w → G.degree v = 2 → Cᶜ.card < 3 * s r + s w → Better G C v r

theorem isolated (h : mostafaProblemTwoEligible G) (core : Core G C)
    (choice : ShortChoice G h C) (enough : Enough G C s) (hr : r ∈ roots G C)
    (alone : ∀ x ∈ roots G C, ¬ G.Adj r x) (big : Cᶜ.card < 3 * s r) :
    ComparisonsAt G h := by
  obtain ⟨v,w,hv,hw,e,f,ne⟩ := neighbors core (Finset.mem_filter.mp hr).1
  have p := enough hr hv hw e f ne (two core hv (fun m => alone v m e)) (by omega)
  have q := enough hr hw hv f e ne.symm (two core hw (fun m => alone w m f)) (by omega)
  intro _ _
  exact two_edges h core choice p q (fun eq => ne (congrArg Prod.fst eq))

theorem adjacent (core : Core G C) (enough : Enough G C s)
    (pair : roots G C = {r,t}) (e : G.Adj r t) (size : Cᶜ.card < 3 * s r + s t) :
    ∃ v, Better G C v r := by
  have hr : r ∈ roots G C := by simp [pair]
  have ht : t ∈ roots G C := by simp [pair]
  have a := (Finset.mem_filter.mp hr).1
  have b := (Finset.mem_filter.mp ht).1
  let N := C.filter (G.Adj r)
  have card : N.card = 2 := core.two r a
  have tN : t ∈ N := Finset.mem_filter.mpr ⟨b,e⟩
  have pos : 0 < (N.erase t).card := by rw [Finset.card_erase_of_mem tN,card]; decide
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
  obtain ⟨vc,ev⟩ := Finset.mem_filter.mp mem
  have out : v ∉ roots G C := by simp [pair,ne,ev.ne.symm]
  exact ⟨v,enough hr vc b ev e ne (two core vc out) size⟩

theorem small_roots (h : mostafaProblemTwoEligible G) (core : Core G C)
    (choice : ShortChoice G h C) (enough : Enough G C s)
    (ex : (roots G C).Nonempty) (pos : ∀ r ∈ roots G C, 0 < s r)
    (total : (∑ r ∈ roots G C, s r) = Cᶜ.card) (small : (roots G C).card ≤ 2) :
    ComparisonsAt G h := by
  have num := Finset.card_pos.mpr ex
  rcases (show (roots G C).card = 1 ∨ (roots G C).card = 2 by omega) with one | two'
  · obtain ⟨r,er⟩ := Finset.card_eq_one.mp one
    have hr : r ∈ roots G C := by simp [er]
    have pr := pos r hr
    simp only [er,Finset.sum_singleton] at total
    exact isolated h core choice enough hr (by simp [er]) (by omega)
  obtain ⟨r,t,ne,er⟩ := Finset.card_eq_two.mp two'
  have hr : r ∈ roots G C := by simp [er]
  have ht : t ∈ roots G C := by simp [er]
  have pr := pos r hr
  have pt := pos t ht
  simp only [er,Finset.sum_pair ne] at total
  by_cases e : G.Adj r t
  · obtain ⟨x,p⟩ := adjacent core enough er e (by omega)
    have rev : roots G C = {t,r} := er.trans (Finset.pair_comm _ _)
    obtain ⟨y,q⟩ := adjacent core enough rev e.symm (by omega)
    intro _ _
    exact two_edges h core choice p q (fun eq => ne (congrArg Prod.snd eq))
  rcases le_total (s t) (s r) with ge | le
  · exact isolated h core choice enough hr (by simp [er,e]) (by omega)
  · have en : ¬ G.Adj t r := fun a => e a.symm
    exact isolated h core choice enough ht (by simp [er,en]) (by omega)

end UnicyclicCases

end

section
open SimpleGraph UnicyclicCore UnicyclicCompare UnicyclicAsymptotic
open scoped Classical

namespace UnicyclicThree

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

private theorem neighbors (core : Core G C) {x : Fin n} (hx : x ∈ C) :
    ∃ u v, u ∈ C ∧ v ∈ C ∧ G.Adj x u ∧ G.Adj x v ∧ u ≠ v := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (C.filter (G.Adj x)).card by rw [core.two _ hx]; decide)
  rw [Finset.mem_filter] at hu hv
  exact ⟨u,v,hu.1,hv.1,hu.2,hv.2,ne⟩

private theorem two_of_small (core : Core G C) {x : Fin n} (hx : x ∈ C)
    (small : ¬3 ≤ G.degree x) : G.degree x = 2 := by
  have sub : C.filter (G.Adj x) ⊆ G.neighborFinset x := by
    intro y hk
    rw [mem_neighborFinset]
    exact (Finset.mem_filter.mp hk).2
  have le := Finset.card_le_card sub
  rw [core.two _ hx, card_neighborFinset_eq_degree] at le
  omega

/-- When all three branches are on the cycle, either each has a
degree-two neighbor, or three consecutive branches give two strict pairs. -/
theorem three (h : mostafaProblemTwoEligible G) {C : Finset (Fin n)}
    (core : Core G C) (hk : branches G h = 3) (long : 3 < C.card)
    (size : (C.filter fun x => 3 ≤ G.degree x).card = 3)
    (gap : ∀ {r v w}, r ∈ C → 3 ≤ G.degree r → v ∈ C → w ∈ C →
      G.Adj r v → G.Adj r w → v ≠ w → G.degree v = 2 →
        WeakPair G v r ∧ (3 ≤ G.degree w → StrictPair G v r)) :
    ComparisonsAt G h := by
  let R := C.filter fun x => 3 ≤ G.degree x
  by_cases all : ∀ r ∈ R, ∃ v, WeakPair G v r
  · obtain ⟨r,s,t,hr,hs,ht,rs,rt,st⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < R.card by rw [show R.card = 3 from size]; decide)
    obtain ⟨a,pa⟩ := all r hr
    obtain ⟨b,pb⟩ := all s hs
    obtain ⟨c,pc⟩ := all t ht
    exact threeWeakLocal G h hk pa pb pc
      (fun eq => rs (congrArg Prod.snd eq))
      (fun eq => rt (congrArg Prod.snd eq))
      (fun eq => st (congrArg Prod.snd eq))
  push Not at all
  obtain ⟨r,hr,none⟩ := all
  obtain ⟨rc,rd⟩ := Finset.mem_filter.mp hr
  obtain ⟨s,t,sc,tc,rs,rt,st⟩ := neighbors core rc
  have sd : 3 ≤ G.degree s := by
    by_contra small
    exact none s (gap rc rd sc tc rs rt st (two_of_small core sc small)).1
  have td : 3 ≤ G.degree t := by
    by_contra small
    exact none t (gap rc rd tc sc rt rs st.symm (two_of_small core tc small)).1
  have eq : {r,s,t} = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk'
      rcases hk' with rfl|rfl|rfl
      · exact hr
      · exact Finset.mem_filter.mpr ⟨sc,sd⟩
      · exact Finset.mem_filter.mpr ⟨tc,td⟩
    · simp [show R.card = 3 from size, rs.ne, rt.ne, st]
  have apart : ¬G.Adj s t := fun e =>
    long.ne' (core.triangle_card rc sc tc rs e rt.symm)
  have endpoint {u : Fin n} (uc : u ∈ C) (ud : 3 ≤ G.degree u)
      (ru : G.Adj r u) (us : ¬G.Adj u s) (ut : ¬G.Adj u t) :
      ∃ v, StrictPair G v u := by
    obtain ⟨a,b,ac,bc,ua,ub,ab⟩ := neighbors core uc
    have other : ∃ v, v ∈ C ∧ G.Adj u v ∧ v ≠ r := by
      by_cases ar : a = r
      · exact ⟨b,bc,ub,by rw [← ar]; exact ab.symm⟩
      · exact ⟨a,ac,ua,ar⟩
    obtain ⟨v,vc,uv,vr⟩ := other
    have small : ¬3 ≤ G.degree v := by
      intro vd
      have vr' : v ∈ R := Finset.mem_filter.mpr ⟨vc,vd⟩
      rw [←eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at vr'
      exact (vr'.resolve_left vr).elim (fun vs => us (vs ▸ uv)) (fun vt => ut (vt ▸ uv))
    exact ⟨v,(gap uc ud vc rc uv ru.symm vr (two_of_small core vc small)).2 rd⟩
  obtain ⟨a,pa⟩ := endpoint sc sd rs (fun e => e.ne rfl) apart
  obtain ⟨b,pb⟩ := endpoint tc td rt (fun e => apart e.symm) (fun e => e.ne rfl)
  apply UnicyclicCompare.compare G h
  intro _ _
  exact .inr (.inr (.inr ⟨a,s,b,t,pa,pb,fun ne => st (congrArg Prod.snd ne)⟩))

end UnicyclicThree

end

section
open scoped Classical
open SimpleGraph UnicyclicCore UnicyclicCompare UnicyclicEdge
open UnicyclicCounts.Graph UnicyclicReduction UnicyclicAsymptotic

namespace UnicyclicCases

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

/-- For up to three roots the only obstruction to a short attachment
    is a degree-two vertex next to a leaf, which gives a weak comparison. -/
theorem comparisons (hn : 9 ≤ n) (h : mostafaProblemTwoEligible G) :
    ComparisonsAt G h := by
  obtain ⟨C,core⟩ := exists_core h.2.1 h.2.2.1
  obtain ⟨root,en,attach⟩ := exists_root h.2.1 core
  let s := fun r => (fiber C root r).card
  have mass : (roots G C).Nonempty ∧ (∀ r ∈ roots G C, 0 < s r) ∧
      (∑ r ∈ roots G C, s r) = Cᶜ.card := root_mass h core en attach
  obtain ⟨ex,pos,total⟩ := mass
  have score {r v w : Fin n} (hr : r ∈ C) (hv : v ∈ C) (hw : w ∈ C)
      (e : G.Adj r v) (f : G.Adj r w) (ne : v ≠ w) (d : G.degree v = 2) :
      3 * (s r : ℚ) + s w - Cᶜ.card ≤
        mostafaProblemTwoBetweenness G r - mostafaProblemTwoBetweenness G v := by
    obtain ⟨σ,hs,he⟩ := core.symmetry hr hv
    have eq := UnicyclicCycleSum.inside_eq h.2.1 core.closed hs r
    rw [he] at eq
    exact gap h.2.1 d e f ne hr hv hw eq attach
  have enough : Enough G C s := by
    intro r v w hr hv hw e f ne d lt
    have gt : (Cᶜ.card : ℚ) < 3 * (s r : ℚ) + s w := by exact_mod_cast lt
    have bound := score (Finset.mem_filter.mp hr).1 hv hw e f ne d
    exact ⟨hv,d,hr,by linarith⟩
  intro low small
  change branches G h ≤ 3 at small
  have sub := subcubic h low
  have rootsBound := roots_le (C := C) h
  have split (eq : ((roots G C).card : ℤ) = branches G h) :
      (∃ i, WeakAt G i) ∨ Cᶜ.card ≤ (roots G C).card := by
    by_cases p : ∃ i, WeakAt G i
    · exact Or.inl p
    refine Or.inr (few_external h core sub (all_on h eq) ?_)
    intro i x di ix dx
    exact p ⟨i,pendantWeak G h di ix dx⟩
  have card : C.card + Cᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have choice : ShortChoice G h C := by
    intro eq short
    exact (split eq).resolve_right (by omega)
  by_cases few : (roots G C).card ≤ 2
  · exact small_roots h core choice enough ex pos total few low small
  have size : (roots G C).card = 3 := by omega
  have hk : branches G h = 3 := by omega
  rcases split (by omega) with ⟨i,weak⟩|bound
  · have a := weakRow G h i weak
    have z : 0 ≤ zeros G h := by unfold zeros; rw [zeroCard]; positivity
    change branches G h * (4 - branches G h) ≤ amount G h + branches G h * zeros G h
    rw [hk]
    omega
  have long : 3 < C.card := by omega
  refine UnicyclicThree.three h core hk long size ?_ low small
  intro r v w hr dr hv hw e f ne d
  have pr := pos r (Finset.mem_filter.mpr ⟨hr,dr⟩)
  have value := score hr hv hw e f ne d
  have positive : 0 < mostafaProblemTwoBetweenness G v :=
    (scoreNonneg G v).lt_of_ne (fun eq => (ne_of_gt long) (nonpositive core hv eq.symm))
  have num : (Cᶜ.card : ℚ) ≤ 3 * (s r : ℚ) + s w := by exact_mod_cast
    (show Cᶜ.card ≤ 3 * s r + s w by omega)
  refine ⟨⟨⟨d,positive⟩,dr,by linarith⟩,?_⟩
  intro dw
  have pw := pos w (Finset.mem_filter.mpr ⟨hw,dw⟩)
  exact ⟨⟨d,positive⟩,dr,(enough (Finset.mem_filter.mpr ⟨hr,dr⟩) hv hw e f ne d
    (by omega)).2.2.2⟩

end UnicyclicCases

end
