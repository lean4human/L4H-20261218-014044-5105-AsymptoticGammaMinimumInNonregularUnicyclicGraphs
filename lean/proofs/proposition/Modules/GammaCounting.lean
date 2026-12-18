import Target

section
/- The count reduction of Mostafa, arXiv:2612.25511v1, and ElonSG's
   issue 2 on the Lean4Human unicyclic problem motivate these hypotheses.
   The inequalities and equality test below apply at every order n >= 8.
   The graph-theoretic derivation of the hypotheses is in ../README.md. -/
namespace UnicyclicCounts

def margin (n S D : Int) : Int := (n - 6) * S - 4 * D

theorem crossMultiply (n C D : Int) :
    (n - 4) * (C - D) - 2 * (C + D) = margin n (C - D) D := by
  unfold margin
  grind

private theorem compare {n S D L U : Int} (hn : 8 ≤ n) (hs : L ≤ S) (hd : D ≤ U) :
    margin n L U ≤ margin n S D := by
  have p := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ n - 6 by omega)
  unfold margin
  omega

/-- Counts from the written proof. Here S = C - D, d is the total degree
    excess above three, and z counts the degree-two vertices with score zero. -/
structure Counts (n k d h a z b e S D : Int) : Prop where
  order : 8 ≤ n
  branches : 1 ≤ k
  high : 0 ≤ h
  high_le : h ≤ k
  excess : h ≤ d
  vertices : n = 2*k + d + a + z
  nonneg : 0 ≤ a ∧ 0 ≤ z ∧ 0 ≤ b ∧ 0 ≤ e ∧ 0 ≤ D
  triangle : z ≤ 2
  discord : 2*D ≤ 2*(k*a-b-e+k*h) - h*(h+1)
  surplus : 2*S ≥ 2*(d*a+k*k+z*k+(d-h)*k+2*b+e) + h*(h+1)
  subExact : h = 0 → d = 0 ∧ S = k*(k+z)+2*b+e ∧ D = k*a-b-e

/-- The score comparisons used in the proof, separated from the raw counts. -/
structure Geometry (n k h a z b e : Int) : Prop where
  one : k = 1 → z = 2 ∨ (z = 0 ∧ 3 ≤ b)
  oneTriangle : h = 0 → k = 1 → z = 2 → 1 ≤ b ∧ 1 ≤ e
  twoHigh : 1 ≤ h → k = 2 → 0 < a → 2 ≤ z + b
  twoTriangle : h = 0 → k = 2 → z = 1 → (4 ≤ b ∨ (2 ≤ b ∧ 1 ≤ e))
  twoLong : h = 0 → k = 2 → z = 0 → 3 ≤ b ∧ (n = 8 → 4 ≤ b)
  three : h = 0 → k = 3 → z = 0 →
    (3 ≤ b+e ∨ 2 ≤ b ∨ (n = 8 ∧ 2 ≤ b+e))

variable {n k d h a z b e S D : Int}

theorem crude (c : Counts n k d h a z b e S D) :
    k*k ≤ S ∧ D ≤ k*(n-2*k) := by
  rcases c with ⟨hn, hk, hh, hl, hd, hv, ⟨ha,hz,hb,he,hD⟩, ht, hu, hs, _⟩
  have p₁ := Int.mul_nonneg (show 0 ≤ d by omega) ha
  have p₂ := Int.mul_nonneg hz (show 0 ≤ k by omega)
  have p₃ := Int.mul_nonneg (show 0 ≤ d-h by omega) (show 0 ≤ k by omega)
  have p₄ := Int.mul_nonneg hh (show 0 ≤ h+1 by omega)
  have p₅ := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ n-2*k-a-h by omega)
  grind

theorem many (c : Counts n k d h a z b e S D) (hk : 4 ≤ k) :
    0 < margin n S D := by
  obtain ⟨hs,hd⟩ := crude c
  have hn := c.order
  have hm := compare hn hs hd
  have p := Int.mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ n by omega)
  have q := Int.mul_pos (show 0 < k by omega) (show 0 < (k-4)*n+2*k by omega)
  unfold margin at *
  grind

theorem highDegree (c : Counts n k d h a z b e S D) (g : Geometry n k h a z b e)
    (hk : k ≤ 3) (hh : 1 ≤ h) : 0 < margin n S D := by
  rcases c with ⟨hn, hk₀, _, hl, hd, hv, ⟨ha,hz,hb,he,hD⟩, ht, hu, hs, _⟩
  have pa := Int.mul_nonneg (show 0 ≤ d-1 by omega) ha
  have da : a ≤ d*a := by grind
  have ph := Int.mul_nonneg (show 0 ≤ n-8 by omega) ha
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl|rfl|rfl
  · have h1 := g.one rfl
    have hh1 : h = 1 := by omega
    subst h
    have low : D + 4 ≤ S := by grind
    have up : D ≤ n - 5 := by grind
    have hm := compare hn low (Int.le_refl D)
    have p := Int.mul_nonneg (show 0 ≤ n-8 by omega) hD
    unfold margin at *
    grind
  · have small : h = 1 ∨ h = 2 := by omega
    have low : a+5+2*z+2*b ≤ S := by rcases small with rfl|rfl <;> grind
    have up : D ≤ 2*a+1-b := by rcases small with rfl|rfl <;> grind
    by_cases eq : a = 0
    · have hm := compare hn (show 5 ≤ S by omega) (show D ≤ 1 by omega)
      unfold margin at *
      grind
    · have gap := g.twoHigh hh rfl (by omega)
      have hm := compare hn (show a+9 ≤ S by omega) up
      unfold margin at *
      grind
  · have small : h = 1 ∨ h = 2 ∨ h = 3 := by omega
    have low : a+10 ≤ S := by rcases small with rfl|rfl|rfl <;> grind
    have joint : 2*D ≤ 6*a+4+(S-a-10) := by
      rcases small with rfl|rfl|rfl <;> grind
    have p := Int.mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ S-a-10 by omega)
    unfold margin
    grind

theorem subcubic (c : Counts n k d h a z b e S D) (g : Geometry n k h a z b e)
    (hk : k ≤ 3) (hh : h = 0) :
    0 < margin n S D ∨ (margin n S D = 0 ∧ k = 2 ∧ z = 2 ∧ b = 0 ∧ e = 0) := by
  obtain ⟨rfl,hs,hd⟩ := c.subExact hh
  have hn := c.order
  have hv := c.vertices
  have ht := c.triangle
  obtain ⟨ha,hz,hb,he,hD⟩ := c.nonneg
  have hk₀ := c.branches
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl|rfl|rfl
  · left
    rcases g.one rfl with tri|long
    · have shape := g.oneTriangle hh rfl tri
      have hm := compare hn (show 6 ≤ S by omega) (show D ≤ n-6 by omega)
      unfold margin at *
      grind
    · have hm := compare hn (show 7 ≤ S by omega) (show D ≤ n-5 by omega)
      unfold margin at *
      grind
  · have zs : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases zs with rfl|rfl|rfl
    · left
      obtain ⟨base, endpoint⟩ := g.twoLong hh rfl rfl
      by_cases hn8 : n = 8
      · have extra := endpoint hn8
        have hm := compare hn (show 12 ≤ S by omega) (show D ≤ 4 by omega)
        unfold margin at *
        grind
      · have hm := compare hn (show 10 ≤ S by omega) (show D ≤ 2*(n-4)-3 by omega)
        unfold margin at *
        grind
    · left
      have shape := g.twoTriangle hh rfl rfl
      have hm := compare hn (show 11 ≤ S by omega) (show D ≤ 2*(n-5)-3 by omega)
      unfold margin at *
      grind
    · have p := Int.mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ 2*b+e by omega)
      subst S D
      unfold margin
      grind
  · left
    by_cases tri : z = 0
    · have shape := g.three hh rfl tri
      by_cases special : n = 8 ∧ 2 ≤ b+e
      · have hm := compare hn (show 11 ≤ S by omega) (show D ≤ 4 by omega)
        unfold margin at *
        grind
      · have hm := compare hn (show 12 ≤ S by omega) (show D ≤ 3*(n-6)-1 by omega)
        unfold margin at *
        grind
    · have hm := compare hn (show 12 ≤ S by omega) (show D ≤ 3*(n-7) by omega)
      unfold margin at *
      grind

/-- The arithmetic inequality and the exact numerical equality case. -/
theorem classification (c : Counts n k d h a z b e S D) (g : Geometry n k h a z b e) :
    0 < S ∧ 0 ≤ margin n S D ∧
    (margin n S D = 0 ↔ h = 0 ∧ k = 2 ∧ z = 2 ∧ b = 0 ∧ e = 0) := by
  have hk := c.branches
  have ps := (crude c).1
  have pk := Int.mul_pos (show 0 < k by omega) (show 0 < k by omega)
  refine ⟨by omega, ?_⟩
  have split : 0 < margin n S D ∨
      (margin n S D = 0 ∧ h = 0 ∧ k = 2 ∧ z = 2 ∧ b = 0 ∧ e = 0) := by
    by_cases hm : 4 ≤ k
    · exact Or.inl (many c hm)
    by_cases hh : h = 0
    · have hsub := subcubic c g (by omega) hh
      omega
    · have hl := c.high
      exact Or.inl (highDegree c g (by omega) (by omega))
  refine ⟨by omega, ?_⟩
  constructor
  · omega
  · rintro ⟨hh,rfl,rfl,rfl,rfl⟩
    obtain ⟨rfl,hs,hd⟩ := c.subExact hh
    have hv := c.vertices
    subst S D
    unfold margin
    grind

private theorem fractionLt {x y u v : Int} (hy : 0 < y) (hv : 0 < v) :
    (x:Rat) / y < (u:Rat) / v ↔ x*v < u*y := by
  have py : (0:Rat) < y := Rat.intCast_lt_intCast.mpr hy
  have pv : (0:Rat) < v := Rat.intCast_lt_intCast.mpr hv
  have shift (a b c : Rat) : a / b * c = (a*c)/b := by
    simp only [Rat.div_def]
    grind
  rw [Rat.lt_div_iff pv, shift, Rat.div_lt_iff py, ← Rat.intCast_mul, ← Rat.intCast_mul,
      Rat.intCast_lt_intCast]

/-- Exact rational conclusion under the count and geometric hypotheses. -/
theorem gammaBound {C : Int} (c : Counts n k d h a z b e (C-D) D)
    (g : Geometry n k h a z b e) :
    0 < C+D ∧
    2 / ((n:Rat)-4) ≤ ((C:Rat)-D)/(C+D) ∧
    (((C:Rat)-D)/(C+D) = 2 / ((n:Rat)-4) ↔
      h = 0 ∧ k = 2 ∧ z = 2 ∧ b = 0 ∧ e = 0) := by
  obtain ⟨pos, bound, eq⟩ := classification c g
  have m := crossMultiply n C D
  have hn := c.order
  have dn := c.nonneg
  have py : 0 < n-4 := by omega
  have pv : 0 < C+D := by omega
  have left := fractionLt (x := C-D) (u := 2) pv py
  have right := fractionLt (x := 2) (u := C-D) py pv
  simp only [Rat.intCast_sub, Rat.intCast_add] at left right
  have lo : 2 / ((n:Rat)-4) ≤ ((C:Rat)-D)/(C+D) := by
    apply Rat.not_lt.mp
    intro bad
    have hh := left.mp bad
    grind
  refine ⟨pv, lo, ?_⟩
  rw [← eq]
  constructor
  · intro witness
    have hi := Rat.not_lt.mpr (show ((C:Rat)-D)/(C+D) ≤ 2 / ((n:Rat)-4) by
      rw [witness])
    have no := mt right.mpr hi
    grind
  · intro equal
    apply Rat.le_antisymm _ lo
    apply Rat.not_lt.mp
    intro bad
    have hh := right.mp bad
    grind

/-- The triangle-cherry data meet every arithmetic hypothesis, for every n >= 8. -/
theorem cherry (hn : 8 ≤ n) :
    Counts n 2 0 0 (n-6) 2 0 0 ((2*n-4)-(2*n-12)) (2*n-12) ∧
    Geometry n 2 0 (n-6) 2 0 0 := by
  constructor <;> constructor <;> grind

end UnicyclicCounts

end

section
/- Vertex and pair counting for Mostafa's problem 2. Distinct list positions
   represent distinct vertices even if their degrees and scores coincide. -/
namespace UnicyclicCounts
namespace Rows

structure Vertex where
  deg : Int
  score : Rat
  positive_degree : 1 ≤ deg
  nonneg : 0 ≤ score
  leaf_zero : deg = 1 → score = 0
  branch_positive : 3 ≤ deg → 0 < score

abbrev Weight := Vertex → Int
abbrev Pair := Vertex → Vertex → Int

def total (f : Weight) : List Vertex → Int
  | [] => 0
  | x :: xs => f x + total f xs

def pairs (f : Pair) : List Vertex → Int
  | [] => 0
  | x :: xs => total (f x) xs + pairs f xs

private theorem linear (f g : Weight) (a b : Int) (xs : List Vertex) :
    total (fun x => a*f x+b*g x) xs = a*total f xs+b*total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total]; grind

private theorem pairLinear (f g : Pair) (a b : Int) (xs : List Vertex) :
    pairs (fun x y => a*f x y+b*g x y) xs = a*pairs f xs+b*pairs g xs := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs]
    rw [linear (f x) (g x) a b xs]
    grind

private theorem totalLe {f g : Weight} (h : ∀ x, f x ≤ g x) (xs : List Vertex) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact Int.add_le_add (h x) ih

private theorem pairLe {f g : Pair} (h : ∀ x y, f x y ≤ g x y) (xs : List Vertex) :
    pairs f xs ≤ pairs g xs := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => exact Int.add_le_add (totalLe (h x) xs) ih

private theorem pairNN {f : Pair} (h : ∀ x y, 0 ≤ f x y) (xs : List Vertex) :
    0 ≤ pairs f xs := by
  have hz : pairs (fun _ _ => 0) xs = 0 := by
    simpa using pairLinear f f 0 0 xs
  exact hz ▸ pairLe (f := fun _ _ => 0) h xs

def cross (f g : Weight) (x y : Vertex) := f x*g y + g x*f y

theorem pairProduct (f g : Weight) (xs : List Vertex) :
    pairs (cross f g) xs + total (fun x => f x*g x) xs = total f xs*total g xs := by
  induction xs with
  | nil => simp [total, pairs]
  | cons x xs ih =>
    have row : total (cross f g x) xs = f x*total g xs+g x*total f xs :=
      linear g f (f x) (g x) xs
    simp only [total, pairs, row]
    grind

private theorem disjointProduct (f g : Weight) (h : ∀ x, f x*g x = 0)
    (xs : List Vertex) : pairs (cross f g) xs = total f xs*total g xs := by
  have hz : total (fun x => f x*g x) xs = 0 := by
    induction xs <;> simp_all [total]
  simpa [hz] using pairProduct f g xs

def leaf (x : Vertex) : Int := if x.deg = 1 then 1 else 0
def active (x : Vertex) : Int := if x.deg = 2 ∧ 0 < x.score then 1 else 0
def zero (x : Vertex) : Int := if x.deg = 2 ∧ x.score = 0 then 1 else 0
def branch (x : Vertex) : Int := if 3 ≤ x.deg then 1 else 0
def high (x : Vertex) : Int := if 4 ≤ x.deg then 1 else 0
def excess (x : Vertex) : Int := if 3 ≤ x.deg then x.deg-3 else 0

def concord (x y : Vertex) : Int :=
  if (x.deg < y.deg ∧ x.score < y.score) ∨ (y.deg < x.deg ∧ y.score < x.score) then 1 else 0
def discord (x y : Vertex) : Int :=
  if (x.deg < y.deg ∧ y.score < x.score) ∨ (y.deg < x.deg ∧ x.score < y.score) then 1 else 0
def mixed := cross active branch
def good (x y : Vertex) := mixed x y * concord x y
def tied (x y : Vertex) : Int := if x.score = y.score then mixed x y else 0

def scoreProduct (x y : Vertex) :=
  ((x.deg:Rat)-y.deg)*(x.score-y.score)

theorem productSigns (x y : Vertex) :
    concord x y = (if 0 < scoreProduct x y then 1 else 0) ∧
    discord x y = (if scoreProduct x y < 0 then 1 else 0) := by
  unfold concord discord scoreProduct
  by_cases h : y.deg < x.deg
  · have p : (0:Rat) < (x.deg:Rat) - y.deg :=
      (Rat.lt_iff_sub_pos _ _).mp (Rat.intCast_lt_intCast.mpr h)
    simp only [Rat.mul_pos_iff_of_pos_left p, Rat.mul_neg_iff_of_pos_left p]
    grind
  by_cases he : y.deg = x.deg
  · rw [he, Rat.sub_self, Rat.zero_mul]
    grind
  have p : (0:Rat) < (y.deg:Rat) - x.deg :=
    (Rat.lt_iff_sub_pos _ _).mp (Rat.intCast_lt_intCast.mpr (by omega))
  have rev : ((x.deg:Rat)-y.deg)*(x.score-y.score) =
      ((y.deg:Rat)-x.deg)*(y.score-x.score) := by grind
  simp only [rev, Rat.mul_pos_iff_of_pos_left p, Rat.mul_neg_iff_of_pos_left p]
  grind

def required (x y : Vertex) :=
  cross leaf active x y + cross leaf branch x y + cross zero branch x y
def optional (x y : Vertex) :=
  cross branch high x y - high x*high y

private theorem classes (x : Vertex) :
    (x.deg = 1 ∧ x.score = 0) ∨ (x.deg = 2 ∧ x.score = 0) ∨
    (x.deg = 2 ∧ 0 < x.score) ∨ (x.deg = 3 ∧ 0 < x.score) ∨
    (4 ≤ x.deg ∧ 0 < x.score) := by
  have dp := x.positive_degree
  have sn := x.nonneg
  have l := x.leaf_zero
  have k := x.branch_positive
  grind

private theorem entries (x y : Vertex) :
    0 ≤ discord x y ∧ 0 ≤ good x y ∧ 0 ≤ tied x y ∧
    required x y + good x y ≤ concord x y ∧
    concord x y ≤ required x y + good x y + optional x y ∧
    mixed x y ≤ discord x y + good x y + tied x y ∧
    discord x y + good x y + tied x y ≤ mixed x y + optional x y := by
  unfold good tied required optional mixed cross leaf active branch zero high concord discord
  rcases classes x with ⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩ <;>
    rcases classes y with ⟨dy,sy⟩|⟨dy,sy⟩|⟨dy,sy⟩|⟨dy,sy⟩|⟨dy,sy⟩ <;>
      simp [dx,dy,sx,sy] <;> grind (splits := 20)

private theorem pairAdd (f g : Pair) (xs : List Vertex) :
    pairs (fun x y => f x y + g x y) xs = pairs f xs + pairs g xs := by
  simpa using pairLinear f g 1 1 xs

private theorem pairSub (f g : Pair) (xs : List Vertex) :
    pairs (fun x y => f x y - g x y) xs = pairs f xs - pairs g xs := by
  simpa [Int.sub_eq_add_neg] using pairLinear f g 1 (-1) xs

theorem requiredCount (xs : List Vertex) :
    pairs required xs =
      total leaf xs * (total active xs + total branch xs) + total zero xs * total branch xs := by
  have la := disjointProduct leaf active (by intro x; unfold leaf active; grind) xs
  have lk := disjointProduct leaf branch (by intro x; unfold leaf branch; grind) xs
  have zk := disjointProduct zero branch (by intro x; unfold zero branch; grind) xs
  unfold required
  rw [pairAdd, pairAdd, la, lk, zk]
  grind

theorem mixedCount (xs : List Vertex) :
    pairs mixed xs = total active xs * total branch xs :=
  disjointProduct active branch (by intro x; unfold active branch; grind) xs

theorem optionalCount (xs : List Vertex) :
    2 * pairs optional xs =
      2 * total branch xs * total high xs - total high xs * (total high xs+1) := by
  have bh : (fun x => branch x * high x) = high := by
    funext x
    unfold high branch
    grind
  have hh : (fun x => high x * high x) = high := by
    funext x
    unfold high
    grind
  have p := pairProduct branch high xs
  rw [bh] at p
  have q := pairProduct high high xs
  rw [hh] at q
  unfold cross at q
  rw [pairAdd (fun x y => high x*high y) (fun x y => high x*high y)] at q
  unfold optional
  rw [pairSub]
  grind

private theorem bounds (xs : List Vertex) :
    let C := pairs concord xs
    let D := pairs discord xs
    let b := pairs good xs
    let e := pairs tied xs
    let U := pairs optional xs
    let M := pairs mixed xs
    let R := pairs required xs
    0 ≤ D ∧ 0 ≤ b ∧ 0 ≤ e ∧ R+b ≤ C ∧ C ≤ R+b+U ∧
    M ≤ D+b+e ∧ D+b+e ≤ M+U := by
  have d := pairNN (f := discord) (fun x y => (entries x y).1) xs
  have b := pairNN (f := good) (fun x y => (entries x y).2.1) xs
  have e := pairNN (f := tied) (fun x y => (entries x y).2.2.1) xs
  have l := pairLe (f := fun x y => required x y + good x y) (g := concord)
    (fun x y => (entries x y).2.2.2.1) xs
  have u := pairLe (f := concord) (g := fun x y => required x y + good x y + optional x y)
    (fun x y => (entries x y).2.2.2.2.1) xs
  have p := pairLe (f := mixed) (g := fun x y => discord x y + good x y + tied x y)
    (fun x y => (entries x y).2.2.2.2.2.1) xs
  have q := pairLe (f := fun x y => discord x y + good x y + tied x y)
    (g := fun x y => mixed x y + optional x y) (fun x y => (entries x y).2.2.2.2.2.2) xs
  simp only [pairAdd] at l u p q
  exact ⟨d,b,e,l,u,p,q⟩

private theorem vertexCounts (xs : List Vertex) :
    let k := total branch xs
    let h := total high xs
    let d := total excess xs
    let a := total active xs
    let z := total zero xs
    let l := total leaf xs
    let n : Int := xs.length
    0 ≤ h ∧ h ≤ k ∧ h ≤ d ∧ 0 ≤ a ∧ 0 ≤ z ∧
    n = l+k+a+z ∧ total Vertex.deg xs = 2*n+k+d-l ∧
    (h = 0 → d = 0) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have atom :
        0 ≤ high x ∧ high x ≤ branch x ∧ high x ≤ excess x ∧
        0 ≤ active x ∧ 0 ≤ zero x ∧ 1 = leaf x + branch x + active x + zero x ∧
        x.deg = 2 + branch x + excess x - leaf x ∧ (high x = 0 → excess x = 0) := by
      unfold leaf active zero branch high excess
      rcases classes x with ⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩|⟨dx,sx⟩ <;>
        simp [dx,sx] <;> grind
    simp only [total, List.length_cons]
    omega

/-- Derive every arithmetic hypothesis from the individual rows and four
    global facts. Graph-specific geometry is unnecessary at this stage. -/
theorem pairReduction (xs : List Vertex)
    (hn : 8 ≤ (xs.length:Int)) (hk : 1 ≤ total branch xs)
    (hz : total zero xs ≤ 2) (sum : total Vertex.deg xs = 2*(xs.length:Int)) :
    Counts xs.length (total branch xs) (total excess xs) (total high xs)
      (total active xs) (total zero xs) (pairs good xs) (pairs tied xs)
      (pairs concord xs - pairs discord xs) (pairs discord xs) := by
  obtain ⟨ph,hk',dh,pa,pz,parts,degree,ex⟩ := vertexCounts xs
  have leaves : total leaf xs = total branch xs + total excess xs := by omega
  obtain ⟨d,b,e,l,u,p,q⟩ := bounds xs
  have opt := optionalCount xs
  have mc := mixedCount xs
  have rc := requiredCount xs
  rw [leaves] at rc
  refine ⟨hn,hk,ph,hk',dh,by omega,⟨pa,pz,b,e,d⟩,hz,?_,?_,?_⟩
  · grind
  · grind
  · intro h
    have he := ex h
    have none : pairs optional xs = 0 := by grind
    grind

def cPairs (xs : List Vertex) := pairs (fun x y => if 0 < scoreProduct x y then 1 else 0) xs
def dPairs (xs : List Vertex) := pairs (fun x y => if scoreProduct x y < 0 then 1 else 0) xs

private theorem onlyTwos (xs : List Vertex) :
    0 ≤ total leaf xs ∧ 0 ≤ total branch xs ∧
    (total leaf xs = 0 → total branch xs = 0 → ∀ x ∈ xs, x.deg = 2) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨l,k,all⟩ := ih
    have dp := x.positive_degree
    have localBounds : 0 ≤ leaf x ∧ 0 ≤ branch x ∧
        (leaf x = 0 → branch x = 0 → x.deg = 2) := by
      unfold leaf branch
      grind
    simp only [total]
    refine ⟨by omega, by omega, ?_⟩
    intro l0 k0 y mem
    rcases List.mem_cons.mp mem with rfl|tail
    · omega
    · exact all (by omega) (by omega) y tail

theorem hasBranch (xs : List Vertex)
    (diff : ∃ x ∈ xs, ∃ y ∈ xs, x.deg ≠ y.deg)
    (sum : total Vertex.deg xs = 2*(xs.length:Int)) : 1 ≤ total branch xs := by
  obtain ⟨ph,hk',dh,pa,pz,parts,degree,ex⟩ := vertexCounts xs
  by_cases pos : 1 ≤ total branch xs
  · exact pos
  have hzero : total high xs = 0 := by omega
  have dzero := ex hzero
  have eq := (onlyTwos xs).2.2 (by omega) (by omega)
  obtain ⟨x,hx,y,hy,ne⟩ := diff
  exact False.elim (ne ((eq x hx).trans (eq y hy).symm))

/-- The actual rational comparison for degree-score lists. The hypotheses
    left to graph theory include the local score facts in Vertex and the
    geometric comparisons specific to the few-branch cases. -/
theorem rowGamma (xs : List Vertex)
    (hn : 8 ≤ (xs.length:Int)) (diff : ∃ x ∈ xs, ∃ y ∈ xs, x.deg ≠ y.deg)
    (hz : total zero xs ≤ 2) (sum : total Vertex.deg xs = 2*(xs.length:Int))
    (geo : Geometry xs.length (total branch xs) (total high xs)
      (total active xs) (total zero xs) (pairs good xs) (pairs tied xs)) :
    let C := cPairs xs
    let D := dPairs xs
    0 < C+D ∧
    2 / ((xs.length:Rat)-4) ≤ ((C:Rat)-D)/(C+D) ∧
    (((C:Rat)-D)/(C+D) = 2 / ((xs.length:Rat)-4) ↔
      total high xs = 0 ∧ total branch xs = 2 ∧ total zero xs = 2 ∧
      pairs good xs = 0 ∧ pairs tied xs = 0) := by
  have cEq : concord = fun x y => if 0 < scoreProduct x y then 1 else 0 := by
    funext x y; exact (productSigns x y).1
  have dEq : discord = fun x y => if scoreProduct x y < 0 then 1 else 0 := by
    funext x y; exact (productSigns x y).2
  have result := gammaBound (pairReduction xs hn (hasBranch xs diff sum) hz sum) geo
  unfold cPairs dPairs
  rw [← cEq, ← dEq]
  exact result

end Rows
end UnicyclicCounts

end

section
open SimpleGraph
namespace UnicyclicTriangle

variable {V : Type} {G : SimpleGraph V} {x y z u v w : V}

lemma triangle_not_bridge (xy : G.Adj x y) (xz : G.Adj x z) (zy : G.Adj z y) :
    ¬ G.IsBridge s(x,y) := by
  have a : (G.deleteEdges {s(x,y)}).Adj x z := by
    exact deleteEdges_adj.mpr ⟨xz, by simp [zy.ne, xy.ne]⟩
  have b : (G.deleteEdges {s(x,y)}).Adj z y := by
    exact deleteEdges_adj.mpr ⟨zy, by simp [xz.ne', zy.ne]⟩
  exact fun h => isBridge_iff.mp h (a.reachable.trans b.reachable)

variable [Fintype V]

lemma triangle_vertex (hc : G.Connected) (he : Nat.card G.edgeSet = Nat.card V)
    (xy : G.Adj x y) (xz : G.Adj x z) (zy : G.Adj z y)
    (uv : G.Adj u v) (uw : G.Adj u w) (wv : G.Adj w v) :
    x = u ∨ x = v ∨ x = w := by
  classical
  by_contra! h
  let T := G.deleteEdges {s(x,y)}
  have hT : T.Connected :=
    hc.preconnected.connected_deleteEdges_of_not_isBridge (triangle_not_bridge xy xz zy)
  have htree : T.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hT, ?_⟩
    have lt : Nat.card T.edgeSet < Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
      exact Finset.card_lt_card <| by simpa [T, deleteEdges, edgeFinset]
    have := hT.card_vert_le_card_edgeSet_add_one
    omega
  have keep {a b : V} (e : G.Adj a b) (ha : x ≠ a) (hb : x ≠ b) : T.Adj a b :=
    deleteEdges_adj.mpr ⟨e, by simp [Ne.symm ha, Ne.symm hb]⟩
  have a := keep uv h.1 h.2.1
  have b := keep uw h.1 h.2.2
  have c := keep wv h.2.2 h.2.1
  exact triangle_not_bridge a b c (isAcyclic_iff_forall_adj_isBridge.mp htree.2 a)

variable [DecidableRel G.Adj]

theorem branch (hc : G.Connected) (he : Nat.card G.edgeSet = Nat.card V)
    (hx : 3 ≤ G.degree x) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  obtain ⟨a,b,c,ha,hb,hc',ab,ac,bc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (G.neighborFinset x).card from hx)
  rw [mem_neighborFinset] at ha hb hc'
  by_cases t : G.Adj a b
  · by_cases s : G.Adj b c
    · exact False.elim ((triangle_vertex hc he ha.symm t hb.symm hb hc' s.symm).elim
        ha.ne' (fun h => h.elim ab ac))
    · exact ⟨b,c,hb,hc',bc,s⟩
  · exact ⟨a,b,ha,hb,ab,t⟩

lemma only_two (h : G.degree x = 2) (hy : G.Adj x y) (hz : G.Adj x z)
    (yz : y ≠ z) (hu : G.Adj x u) : u = y ∨ u = z := by
  by_contra! hne
  have big : 2 < (G.neighborFinset x).card := Finset.two_lt_card_iff.mpr
    ⟨u,y,z,by simpa using hu,by simpa using hy,by simpa using hz,
      hne.1,hne.2,yz⟩
  rw [card_neighborFinset_eq_degree, h] at big
  exact lt_irrefl _ big

lemma triangle_branch (hc : G.Connected) (hn : 4 ≤ Nat.card V)
    (xy : G.Adj x y) (xz : G.Adj x z) (zy : G.Adj z y) :
    G.degree x ≠ 2 ∨ G.degree y ≠ 2 ∨ G.degree z ≠ 2 := by
  classical
  by_contra! deg
  let S : Finset V := {x,y,z}
  have closed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S := by
    intro a b ha hab
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (only_two deg.1 xy xz zy.ne' hab)
    · exact (only_two deg.2.1 xy.symm zy.symm xz.ne hab).imp_right Or.inr
    · exact (only_two deg.2.2 xz.symm zy xy.ne hab).imp_right Or.inl
  have all_mem : ∀ a b, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b path
    induction path with
    | nil => exact id
    | cons e _ ih => exact fun ha => ih (closed _ _ ha e)
  have sub : Finset.univ ⊆ S := by
    intro b _
    obtain ⟨path⟩ := hc x b
    exact all_mem x b path (by simp [S])
  have le := Finset.card_le_card sub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at le
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (hn.trans (le.trans Finset.card_le_three))

theorem at_most_two (hc : G.Connected) (he : Nat.card G.edgeSet = Nat.card V)
    (hn : 4 ≤ Nat.card V) (bad : Finset V)
    (degree : ∀ u ∈ bad, G.degree u = 2)
    (simplicial : ∀ u ∈ bad, ∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) :
    bad.card ≤ 2 := by
  classical
  by_cases empty : bad = ∅
  · simp [empty]
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have two : 1 < (G.neighborFinset p).card := by
    rw [card_neighborFinset_eq_degree, degree p hp]
    decide
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
  rw [mem_neighborFinset] at ha hb
  have ba := simplicial p hp b a hb ha ab.symm
  have subset : ∀ u ∈ bad, u = p ∨ u = a ∨ u = b := by
    intro u hu
    have two' : 1 < (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree, degree u hu]
      decide
    obtain ⟨c,hc',d,hd,cd⟩ := Finset.one_lt_card.mp two'
    rw [mem_neighborFinset] at hc' hd
    exact triangle_vertex hc he hc' hd (simplicial u hu d c hd hc' cd.symm) ha hb ba
  rcases triangle_branch hc hn ha hb ba with np | na | nb
  · suffices bad ⊆ {a,b} from (Finset.card_le_card this).trans Finset.card_le_two
    intro u hu
    exact Finset.mem_insert.mpr ((subset u hu).resolve_left (by rintro rfl; exact np (degree _ hu)) |>.imp_right Finset.mem_singleton.mpr)
  · suffices bad ⊆ {p,b} from (Finset.card_le_card this).trans Finset.card_le_two
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (subset u hu).imp_right fun h => h.resolve_left (by rintro rfl; exact na (degree _ hu))
  · suffices bad ⊆ {p,a} from (Finset.card_le_card this).trans Finset.card_le_two
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (subset u hu).imp_right fun h => h.resolve_right (by rintro rfl; exact nb (degree _ hu))

end UnicyclicTriangle

end

section
/- Bridge from the Mostafa frozen target at dc9e69c8 to the degree-score
   counting lemma. The two score hypotheses and the cycle geometry
   hypotheses are left explicit. -/

noncomputable section
open scoped Classical
open UnicyclicCounts.Rows

namespace UnicyclicCounts.Graph

variable {n : ℕ}

theorem finTotal (w : Weight) (r : Fin n → Vertex) :
    total w ((List.finRange n).map r) = ∑ i, w (r i) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, total, ih, Fin.sum_univ_succ]
    rfl

theorem finPairs (w : Pair) (r : Fin n → Vertex) :
    pairs w ((List.finRange n).map r) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then w (r i) (r j) else 0 := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, pairs, finTotal, ih,
      Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ]

/-- The strict inequality selects each pair exactly once. No injectivity
    of the list of records is required. -/
theorem pairCard (r : Fin n → Vertex) (P : Vertex → Vertex → Prop)
    [∀ x y, Decidable (P x y)] :
    pairs (fun x y => if P x y then 1 else 0) ((List.finRange n).map r) =
    (((Finset.univ.filter fun t : Fin n × Fin n => t.1 < t.2).filter
      fun t => P (r t.1) (r t.2)).card : ℤ) := by
  rw [finPairs, ← Finset.sum_boole, Finset.sum_filter, Fintype.sum_prod_type]

variable (G : SimpleGraph (Fin n))

structure ScoreFacts : Prop where
  leaf : ∀ v, G.degree v = 1 → mostafaProblemTwoBetweenness G v = 0
  branch : ∀ v, 3 ≤ G.degree v → 0 < mostafaProblemTwoBetweenness G v

theorem scoreNonneg (v : Fin n) : 0 ≤ mostafaProblemTwoBetweenness G v := by
  unfold mostafaProblemTwoBetweenness
  apply Finset.sum_nonneg
  intro t _
  positivity

variable (h : mostafaProblemTwoEligible G)

include h in
theorem degreePositive (v : Fin n) : 1 ≤ G.degree v := by
  have hn : 4 ≤ n := h.1
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact (G.degree_pos_iff_exists_adj v).mpr (h.2.1.preconnected.exists_adj_of_nontrivial v)

include h in
theorem degreeSum : ∑ v, G.degree v = 2*n := by
  have card : Nat.card G.edgeSet = n := h.2.2.1
  rw [Nat.card_eq_fintype_card] at card
  rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, card]

variable (s : ScoreFacts G)

def vertex (v : Fin n) : Vertex where
  deg := G.degree v
  score := mostafaProblemTwoBetweenness G v
  positive_degree := by exact_mod_cast degreePositive G h v
  nonneg := scoreNonneg G v
  leaf_zero := by intro eq; exact s.leaf v (by exact_mod_cast eq)
  branch_positive := by intro le; exact s.branch v (by exact_mod_cast le)

def rows := (List.finRange n).map (vertex G h s)

@[simp] theorem length_rows : (rows G h s).length = n := by simp [rows]

theorem totalDegree : total Vertex.deg (rows G h s) = 2*((rows G h s).length:ℤ) := by
  rw [length_rows, rows, finTotal]
  change (∑ v, (G.degree v:ℤ)) = _
  exact_mod_cast degreeSum G h

theorem zeroCard :
    total zero (rows G h s) =
      ((Finset.univ.filter fun v => G.degree v = 2 ∧
        mostafaProblemTwoBetweenness G v = 0).card : ℤ) := by
  rw [rows, finTotal, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  have cast : (G.degree i : ℤ) = 2 ↔ G.degree i = 2 := by omega
  simp only [zero, vertex, cast]

theorem zeroBound (hz : (Finset.univ.filter fun v => G.degree v = 2 ∧
    mostafaProblemTwoBetweenness G v = 0).card ≤ 2) :
    total zero (rows G h s) ≤ 2 := by
  rw [zeroCard]
  exact_mod_cast hz

theorem distinctDegrees :
    ∃ x ∈ rows G h s, ∃ y ∈ rows G h s, x.deg ≠ y.deg := by
  obtain ⟨u,v,ne⟩ := h.2.2.2
  refine ⟨vertex G h s u, List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩,
    vertex G h s v, List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩, ?_⟩
  change (G.degree u:ℤ) ≠ (G.degree v:ℤ)
  exact_mod_cast ne

theorem exactPairs :
    cPairs (rows G h s) = ((mostafaProblemTwoPairCounts G).1:ℤ) ∧
    dPairs (rows G h s) = ((mostafaProblemTwoPairCounts G).2:ℤ) := by
  constructor
  · unfold cPairs rows
    rw [pairCard _ (fun x y => 0 < scoreProduct x y)]
    simp [mostafaProblemTwoPairCounts, scoreProduct, vertex]
  · unfold dPairs rows
    rw [pairCard _ (fun x y => scoreProduct x y < 0)]
    simp [mostafaProblemTwoPairCounts, scoreProduct, vertex]

theorem gammaBound (hn : 8 ≤ n) (hz : total zero (rows G h s) ≤ 2)
    (geo : Geometry n (total branch (rows G h s)) (total high (rows G h s))
      (total active (rows G h s)) (total zero (rows G h s))
      (pairs good (rows G h s)) (pairs tied (rows G h s))) :
    let counts := mostafaProblemTwoPairCounts G
    let c : ℚ := counts.1
    let d : ℚ := counts.2
    0 < counts.1 + counts.2 ∧ 2 / ((n:ℚ) - 4) ≤ (c-d)/(c+d) ∧
      ((c-d)/(c+d) = 2 / ((n:ℚ) - 4) ↔
        total high (rows G h s) = 0 ∧ total branch (rows G h s) = 2 ∧
        total zero (rows G h s) = 2 ∧ pairs good (rows G h s) = 0 ∧
        pairs tied (rows G h s) = 0) := by
  have r := rowGamma (rows G h s) (by rw [length_rows]; exact_mod_cast hn)
    (distinctDegrees G h s) hz (totalDegree G h s) (by rw [length_rows]; exact geo)
  obtain ⟨cEq,dEq⟩ := exactPairs G h s
  rw [cEq,dEq,length_rows] at r
  constructor
  · exact_mod_cast r.1
  · simpa using r.2

end UnicyclicCounts.Graph

end

end

section
open SimpleGraph

namespace UnicyclicGeodesic

variable {n : ℕ}

theorem score_nonneg (G : SimpleGraph (Fin n)) (v : Fin n) :
    0 ≤ mostafaProblemTwoBetweenness G v := by
  unfold mostafaProblemTwoBetweenness
  apply Finset.sum_nonneg
  intro p _
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem leaf_not_internal (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel G.Adj] (hd : G.degree v = 1) {x y : Fin n} (w : G.Walk x y)
    (hp : w.IsPath) (hx : x ≠ v) (hy : y ≠ v) : v ∉ w.support := by
  obtain ⟨a, _, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  induction w with
  | nil => simpa using Ne.symm hx
  | @cons x u y hxu tail ih =>
    rw [Walk.support_cons, List.mem_cons]
    rintro (h | h)
    · exact hx h.symm
    by_cases hu : u = v
    · subst u
      cases tail with
      | nil => exact hy rfl
      | @cons _ b _ hvb path =>
        have hxb : x = b := (unique x hxu.symm).trans (unique b hvb).symm
        have nd := hp.support_nodup
        simp [hxb] at nd
    · have nd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at nd
      exact ih (tail.isPath_def.mpr nd.2) hu hy h

theorem score_leaf (G : SimpleGraph (Fin n)) (v : Fin n)
    [adj : DecidableRel G.Adj] (h : G.degree v = 1) :
    mostafaProblemTwoBetweenness G v = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  unfold mostafaProblemTwoBetweenness
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨_,_,hx,hy⟩ := Finset.mem_filter.mp hp
  apply div_eq_zero_iff.mpr
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hg, hv⟩ := Finset.mem_filter.mp hw
  exact @leaf_not_internal n G v adj h _ _ w
    (w.isPath_of_length_eq_dist (mem_finsetWalkLength_iff.mp hg)) hx hy hv

private theorem score_pos_ordered (G : SimpleGraph (Fin n)) (v : Fin n)
    {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hlt : x < y) (hxy : ¬G.Adj x y) :
    0 < mostafaProblemTwoBetweenness G v := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let w : G.Walk x y := Walk.cons hvx.symm (.cons hvy .nil)
  have hd : G.edist x y = 2 :=
    G.edist_eq_two_iff.mpr ⟨hlt.ne,hxy,⟨v,G.mem_commonNeighbors.mpr ⟨hvx.symm,hvy.symm⟩⟩⟩
  have hw : w ∈ G.finsetWalkLength (G.dist x y) x y :=
    mem_finsetWalkLength_iff.mpr (by simp [w, SimpleGraph.dist, hd])
  unfold mostafaProblemTwoBetweenness
  apply Finset.sum_pos'
  · intro p _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hvx.ne.symm,hvy.ne.symm⟩,?_⟩
    apply div_pos
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hw, by simp [w]⟩⟩)
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w,hw⟩)

theorem score_pos (G : SimpleGraph (Fin n)) (v : Fin n)
    {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hne : x ≠ y) (hxy : ¬G.Adj x y) :
    0 < mostafaProblemTwoBetweenness G v := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact score_pos_ordered G v hvx hvy hlt hxy
  · exact score_pos_ordered G v hvy hvx hgt (fun h => hxy h.symm)

end UnicyclicGeodesic

end

section
/- The final step for Mostafa, arXiv:2612.25511v1, Section 6, Problem 2.
   The two graph-theoretic inputs are explicit hypotheses. -/

namespace UnicyclicMinimum

open Filter
open scoped Topology

noncomputable def gamma (counts : ℕ × ℕ) : ℚ :=
  ((counts.1 : ℚ) - counts.2) / ((counts.1 : ℚ) + counts.2)

/-- The precise rational lower bound on the domain defining the infimum. -/
def LowerAt (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), mostafaProblemTwoEligible G →
    0 < (mostafaProblemTwoPairCounts G).1 + (mostafaProblemTwoPairCounts G).2 →
    2 / ((n : ℚ) - 4) ≤ gamma (mostafaProblemTwoPairCounts G)

def AttainedAt (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), mostafaProblemTwoEligible G ∧
    0 < (mostafaProblemTwoPairCounts G).1 + (mostafaProblemTwoPairCounts G).2 ∧
    gamma (mostafaProblemTwoPairCounts G) = 2 / ((n : ℚ) - 4)

/-- These are the two raw counts of the triangle with a path to a cherry. -/
theorem attained_of_counts {n : ℕ} (hn : 8 ≤ n)
    (G : SimpleGraph (Fin n)) (eligible : mostafaProblemTwoEligible G)
    (h : mostafaProblemTwoPairCounts G = (2*n-4, 2*n-12)) : AttainedAt n := by
  refine ⟨G, eligible, ?_, ?_⟩
  · rw [h]
    dsimp
    omega
  · rw [h]
    simp only [gamma, Nat.cast_sub (show 4 ≤ 2*n by omega),
      Nat.cast_sub (show 12 ≤ 2*n by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hnq : (8 : ℚ) ≤ n := by exact_mod_cast hn
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring

theorem minimum_eq {n : ℕ} (lo : LowerAt n) (hi : AttainedAt n) :
    mostafaProblemTwoMinimum n = 2 / ((n : ℝ) - 4) := by
  unfold mostafaProblemTwoMinimum
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨G, hg, hp, he⟩ := hi
    refine ⟨G, hg, hp, ?_⟩
    change _ = (gamma (mostafaProblemTwoPairCounts G) : ℝ)
    rw [he]
    push_cast
    rfl
  · rintro x ⟨G, hg, hp, rfl⟩
    have bound := lo G hg hp
    change _ ≤ (gamma (mostafaProblemTwoPairCounts G) : ℝ)
    exact_mod_cast bound

end UnicyclicMinimum

end

section
open scoped Classical
open UnicyclicCounts UnicyclicCounts.Rows UnicyclicCounts.Graph
open UnicyclicGeodesic UnicyclicMinimum

namespace UnicyclicReduction

variable {n : ℕ} (G : SimpleGraph (Fin n)) (h : mostafaProblemTwoEligible G)
include h

theorem scores : ScoreFacts G := by
  constructor
  · intro v hv
    exact score_leaf G v hv
  · intro v hv
    obtain ⟨a, b, hva, hvb, ab, hn⟩ := UnicyclicTriangle.branch h.2.1
      (by simpa using h.2.2.1 : Nat.card G.edgeSet = Nat.card (Fin n)) hv
    exact score_pos G v hva hvb ab hn

theorem zero_score_card :
    (Finset.univ.filter fun v => G.degree v = 2 ∧ mostafaProblemTwoBetweenness G v = 0).card ≤ 2 := by
  apply UnicyclicTriangle.at_most_two (G := G) h.2.1
    (by simpa using h.2.2.1) (by simpa using h.1)
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  · intro v hv a b hva hvb ab
    by_contra hab
    exact (score_pos G v hva hvb ab hab).ne' (Finset.mem_filter.mp hv).2.2

end UnicyclicReduction

end
