import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

/-
# Erdős 982. Average pinned distances in quadratic planes

Credit: @NikitaSergeev07

Let d be positive and squarefree, congruent to 1 or 2 modulo four.
For n ≥ 2 points of ℚ(√d)² with no three collinear, the sum over
the pins of the numbers of distinct positive distances is at least
n²/2. See average_no_three. This extends the rational-plane inequality
of Wu and Peng, https://hexagonmath.org/pdf/2612.00264v1, using the
local integer model criterion of @Ethant35 in the ancestor reduction.

Clear denominators and write a displacement as (x+u√d, y+v√d).
Equal lengths imply separate equalities for x²+y²+d(u²+v²) and
xu+yv. On any subset seek a nonconstant binary coloring where targets
at the same distance from a pin have the same color. For d ≡ 1 the
first two tests use (x+u)²+(y+v)² modulo four. For d ≡ 2 they use
x²+y²+2(u²+v²) modulo four. In either case the third test uses xu+yv
modulo two. If all tests are constant, both Gaussian coefficient pairs
admit simultaneous division by 1+i, up to translation. This preserves
all the required equalities and halves a positive integral norm.

For the half-rational case in the parent reduction the radical may
be normalized to have a squarefree positive integral square. The
remaining cases are separated modulo eight. The complex squared
modulus of the algebraic integer (√d+i)/2 is (d+1)/4, odd for the
first case and even for the second. Both remain open.
-/

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1 OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p →
  let A := univ.filter (fun i ↦ ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
  let B := univ \ A
  A.card = m →
  (∀ z ∈ B, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ dist (p z) (p i) = dist (p z) (p j)) →
  (∀ X ⊆ B, 2 ≤ X.card → X.card + 2 ≤ m →
    ∃ y ∈ B \ X, 2 < (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun x ↦ dist (p i) (p x)))).card) →
  ∀ r : ℕ, Squarefree r → r%8 = 3 → ∀ w : ℝ,
    (¬∃ q : ℚ, (q : ℝ) = w) → w^2 = (r : ℝ) →
    (∀ z k, ∃ a b : ℚ, p z k = a+b*w) →
  ∃ i, m < (univ.image (fun j ↦ dist (p i) (p j))).card

def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p →
  let A := univ.filter (fun i ↦ ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
  let B := univ \ A
  A.card = m →
  (∀ z ∈ B, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ dist (p z) (p i) = dist (p z) (p j)) →
  (∀ X ⊆ B, 2 ≤ X.card → X.card + 2 ≤ m →
    ∃ y ∈ B \ X, 2 < (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun x ↦ dist (p i) (p x)))).card) →
  ∀ r : ℕ, Squarefree r → r%8 = 7 → ∀ w : ℝ,
    (¬∃ q : ℚ, (q : ℝ) = w) → w^2 = (r : ℝ) →
    (∀ z k, ∃ a b : ℚ, p z k = a+b*w) →
  ∃ i, m < (univ.image (fun j ↦ dist (p i) (p j))).card

/-- The residue of an integer square modulo four is its parity. -/
theorem square_four (z : ℤ) : z^2 % 4 = z % 2 := by
  have h : z = 2*(z/2) ∨ z = 2*(z/2)+1 := by omega
  rcases h with h | h
  · have hh : z^2 = 4*((z/2)^2) := by
      conv_lhs => rw [h]
      ring
    omega
  have hh : z^2 = 4*((z/2)^2+z/2)+1 := by
    conv_lhs => rw [h]
    ring
  omega

theorem product_two {x y u v : ℤ} (hx : x%2 = u%2) (hy : y%2 = v%2) :
    (x*y)%2 = (u*v)%2 := by
  rw [Int.mul_emod, hx, hy, ← Int.mul_emod]

theorem same_bits {x y u v : ℤ} (hx : x%2 = u%2) (hy : y%2 = v%2) :
    (x*u+y*v)%2 = (x+y)%2 := by
  have hx' := product_two (rfl : x%2 = x%2) hx.symm
  have hy' := product_two (rfl : y%2 = y%2) hy.symm
  have hs := pair_parity x y
  rw [sq,sq] at hs
  omega

theorem equal_bits {x y u v : ℤ} (hx : x%2 = y%2) (hu : x%2 = (u+v)%2) :
    (x*u+y*v)%2 = x%2 := by
  have hv := product_two hx.symm (rfl : v%2 = v%2)
  have he := product_two (rfl : x%2 = x%2) hu.symm
  rw [mul_add, ← sq] at he
  have hs := square_four x
  omega

theorem first_residue {r : ℤ} (hr : r%4 = 1) (x y u v : ℤ) :
    (x^2+y^2+r*(u^2+v^2)+2*(x*u+y*v))%4 = ((x+u)^2+(y+v)^2)%4 := by
  have hh : x^2+y^2+r*(u^2+v^2)+2*(x*u+y*v) =
      (x+u)^2+(y+v)^2+4*((r/4)*(u^2+v^2)) := by
    have h : r = 1+4*(r/4) := by omega
    linear_combination (u^2+v^2)*h
  omega

theorem second_residue {r : ℤ} (hr : r%4 = 2) (x y u v : ℤ) :
    (x^2+y^2+r*(u^2+v^2))%4 = (x^2+y^2+2*(u^2+v^2))%4 := by
  have hh : x^2+y^2+r*(u^2+v^2) = x^2+y^2+2*(u^2+v^2)+4*((r/4)*(u^2+v^2)) := by
    have h : r = 2+4*(r/4) := by omega
    linear_combination (u^2+v^2)*h
  omega

theorem odd_refine {x y : ℤ} (h : (x+y)%2 = 0) : (x^2+y^2)%4 = 2*(x%2) := by
  have hx := square_four x
  have hy := square_four y
  have he : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases he with he | he <;> omega

theorem even_refine {x y u v : ℤ} (h : (x+y)%2 = 0) :
    (x^2+y^2+2*(u^2+v^2))%4 = 2*((x+u+v)%2) := by
  have hx := odd_refine h
  have hy := pair_parity u v
  have he : x%2 = 0 ∨ x%2 = 1 := by omega
  have hf : (u+v)%2 = 0 ∨ (u+v)%2 = 1 := by omega
  rcases he with he | he <;> rcases hf with hf | hf <;> omega

/-- For d = 1 or 2 modulo four, three successive parity tests
either separate the targets, or permit Gaussian division by 1+i
on both pairs of integer coefficients. -/
theorem common_parity {ι : Type} (S : Finset ι) (d : ι → ι → ℝ)
    {r : ℤ} (hr : r%4 = 1 ∨ r%4 = 2) (X Y U V : ι → ℤ)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, d i j = d i k →
      (X i-X j)^2+(Y i-Y j)^2+r*((U i-U j)^2+(V i-V j)^2) =
        (X i-X k)^2+(Y i-Y k)^2+r*((U i-U k)^2+(V i-V k)^2) ∧
      (X i-X j)*(U i-U j)+(Y i-Y j)*(V i-V j) =
        (X i-X k)*(U i-U k)+(Y i-Y k)*(V i-V k))
    (hconst : ∀ F : ι → ℤ, (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, d i j = d i k →
      (F i-F j)%2 = (F i-F k)%2) → ∀ i ∈ S, ∀ j ∈ S, (F i-F j)%2 = 0) :
    ∀ i ∈ S, ∀ j ∈ S, (X i-X j + (Y i-Y j))%2 = 0 ∧
      (U i-U j + (V i-V j))%2 = 0 := by
  rcases hr with hr | hr
  · have hh (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (k : ι) (hk : k ∈ S)
        (he : d i j = d i k) :
        ((X i-X j+(U i-U j))^2+(Y i-Y j+(V i-V j))^2)%4 =
          ((X i-X k+(U i-U k))^2+(Y i-Y k+(V i-V k))^2)%4 := by
      obtain ⟨h₁,h₂⟩ := ht i hi j hj k hk he
      rw [← first_residue hr,← first_residue hr,h₁,h₂]
    have h₁ := hconst (fun i ↦ X i+U i+(Y i+V i)) (by
      intro i hi j hj k hk he
      have h := hh i hi j hj k hk he
      have hj' := pair_parity (X i-X j+(U i-U j)) (Y i-Y j+(V i-V j))
      have hk' := pair_parity (X i-X k+(U i-U k)) (Y i-Y k+(V i-V k))
      omega)
    have h₂ := hconst (fun i ↦ X i+U i) (by
      intro i hi j hj k hk he
      have h := hh i hi j hj k hk he
      have hj' := h₁ i hi j hj
      have hk' := h₁ i hi k hk
      rw [odd_refine (by omega),odd_refine (by omega)] at h
      omega)
    have h₃ := hconst (fun i ↦ X i+Y i) (by
      intro i hi j hj k hk he
      have h := congrArg (fun z : ℤ ↦ z%2) (ht i hi j hj k hk he).2
      have hj' := h₁ i hi j hj
      have hk' := h₁ i hi k hk
      have hj'' := h₂ i hi j hj
      have hk'' := h₂ i hi k hk
      rw [same_bits (by omega) (by omega),same_bits (by omega) (by omega)] at h
      omega)
    intro i hi j hj
    have hu := h₁ i hi j hj
    have hv := h₃ i hi j hj
    omega
  have hh (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (k : ι) (hk : k ∈ S)
      (he : d i j = d i k) :
      ((X i-X j)^2+(Y i-Y j)^2+2*((U i-U j)^2+(V i-V j)^2))%4 =
        ((X i-X k)^2+(Y i-Y k)^2+2*((U i-U k)^2+(V i-V k)^2))%4 := by
    rw [← second_residue hr,← second_residue hr,(ht i hi j hj k hk he).1]
  have h₁ := hconst (fun i ↦ X i+Y i) (by
    intro i hi j hj k hk he
    have h := hh i hi j hj k hk he
    have hj' := pair_parity (X i-X j) (Y i-Y j)
    have hk' := pair_parity (X i-X k) (Y i-Y k)
    omega)
  have h₂ := hconst (fun i ↦ X i+U i+V i) (by
    intro i hi j hj k hk he
    have h := hh i hi j hj k hk he
    have hj' := h₁ i hi j hj
    have hk' := h₁ i hi k hk
    rw [even_refine (by omega),even_refine (by omega)] at h
    omega)
  have h₃ := hconst X (by
    intro i hi j hj k hk he
    have h := congrArg (fun z : ℤ ↦ z%2) (ht i hi j hj k hk he).2
    have hj' := h₁ i hi j hj
    have hk' := h₁ i hi k hk
    have hj'' := h₂ i hi j hj
    have hk'' := h₂ i hi k hk
    rw [equal_bits (by omega) (by omega),equal_bits (by omega) (by omega)] at h
    omega)
  intro i hi j hj
  have hx := h₁ i hi j hj
  have hu := h₂ i hi j hj
  have hv := h₃ i hi j hj
  omega

theorem halve_norm {x y a b : ℤ} (ha : 2*a = x+y) (hb : 2*b = x-y) :
    2*(a^2+b^2) = x^2+y^2 := by
  nlinarith only [congrArg (fun z : ℤ ↦ z^2) ha, congrArg (fun z : ℤ ↦ z^2) hb]

theorem halve_dot {x y u v a b c e : ℤ}
    (ha : 2*a = x+y) (hb : 2*b = x-y) (hc : 2*c = u+v) (he : 2*e = u-v) :
    2*(a*c+b*e) = x*u+y*v := by
  nlinarith only [congrArg₂ (· * ·) ha hc, congrArg₂ (· * ·) hb he]

/-- A nonconstant tie-preserving binary coloring is already a valid
integer model. -/
theorem binary_model {ι : Type} (S : Finset ι) (d : ι → ι → ℝ)
    (F : ι → ℤ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, d i j = d i k →
      (F i-F j)%2 = (F i-F k)%2)
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (hne : (F x-F y)%2 ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ A B : ι → ℤ, 0 < (A i - A j)^2 + (B i - B j)^2 ∧
      ∀ l ∈ S, ∀ s ∈ S, ∀ t ∈ S, d l s = d l t →
        (A l-A s)^2+(B l-B s)^2 = (A l-A t)^2+(B l-B t)^2 := by
  refine ⟨x,hx,y,hy,(fun i ↦ F i%2),(fun _ ↦ 0),?_,?_⟩
  · have hh : F x % 2 - F y % 2 ≠ 0 := by omega
    simpa using sq_pos_of_ne_zero hh
  intro l hl s hs t ht he
  have hh := hf l hl s hs t ht he
  dsimp only
  rw [show F s % 2 = F t % 2 by omega]

/-- Minimize a positive coefficient norm. A simultaneous division
by 1+i would halve that norm, so at least one test must separate. -/
theorem radical_model {ι : Type} (S : Finset ι) (d : ι → ι → ℝ)
    {r : ℤ} (hr : r%4 = 1 ∨ r%4 = 2) (X Y U V : ι → ℤ)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, d i j = d i k →
      (X i-X j)^2+(Y i-Y j)^2+r*((U i-U j)^2+(V i-V j)^2) =
        (X i-X k)^2+(Y i-Y k)^2+r*((U i-U k)^2+(V i-V k)^2) ∧
      (X i-X j)*(U i-U j)+(Y i-Y j)*(V i-V j) =
        (X i-X k)*(U i-U k)+(Y i-Y k)*(V i-V k))
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S)
    (hne : 0 < (X x-X y)^2+(Y x-Y y)^2 + ((U x-U y)^2+(V x-V y)^2)) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ A B : ι → ℤ, 0 < (A i - A j)^2 + (B i - B j)^2 ∧
      ∀ l ∈ S, ∀ s ∈ S, ∀ t ∈ S, d l s = d l t →
        (A l-A s)^2+(B l-B s)^2 = (A l-A t)^2+(B l-B t)^2 := by
  let D := fun (f g : ι → ℤ) i j ↦ (f i-f j)^2+(g i-g j)^2
  let E := fun (f g h k : ι → ℤ) i j ↦ (f i-f j)*(h i-h j)+(g i-g j)*(k i-k j)
  let N := fun (f g h k : ι → ℤ) ↦ D f g x y + D h k x y
  let P := fun t : ℕ ↦ 0 < t ∧ ∃ f g h k : ι → ℤ, N f g h k = t ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, d i j = d i l →
      D f g i j + r*D h k i j = D f g i l + r*D h k i l ∧
      E f g h k i j = E f g h k i l
  have hex : ∃ t, P t := by
    change 0 < N X Y U V at hne
    exact ⟨(N X Y U V).toNat,by omega,X,Y,U,V,by omega,ht⟩
  obtain ⟨hpos,f,g,h,k,hN,hT⟩ := Nat.find_spec hex
  by_contra hb
  have hcommon : ∀ F : ι → ℤ, (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, d i j = d i k →
      (F i-F j)%2 = (F i-F k)%2) → ∀ i ∈ S, ∀ j ∈ S, (F i-F j)%2 = 0 := by
    intro F hf i hi j hj
    by_contra hn
    exact hb (binary_model S d F hf hi hj hn)
  have he := common_parity S d hr f g h k hT hcommon
  let a := fun i ↦ (f i+g i-(f x+g x))/2
  let b := fun i ↦ (f i-g i-(f x-g x))/2
  let c := fun i ↦ (h i+k i-(h x+k x))/2
  let e := fun i ↦ (h i-k i-(h x-k x))/2
  have halves (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      2 * D a b i j = D f g i j ∧ 2 * D c e i j = D h k i j ∧
      2 * E a b c e i j = E f g h k i j := by
    have hu := he i hi x hx
    have hv := he j hj x hx
    have h₁ : 2*(a i-a j) = f i-f j+(g i-g j) := by unfold a; omega
    have h₂ : 2*(b i-b j) = f i-f j-(g i-g j) := by unfold b; omega
    have h₃ : 2*(c i-c j) = h i-h j+(k i-k j) := by unfold c; omega
    have h₄ : 2*(e i-e j) = h i-h j-(k i-k j) := by unfold e; omega
    exact ⟨halve_norm h₁ h₂,halve_norm h₃ h₄,halve_dot h₁ h₂ h₃ h₄⟩
  have hh : 2*N a b c e = N f g h k := by
    obtain ⟨h₁,h₂,_⟩ := halves x hx y hy
    unfold N
    rw [mul_add,h₁,h₂]
  have hP : P (N a b c e).toNat := by
    refine ⟨by omega,a,b,c,e,by omega,?_⟩
    intro i hi j hj l hl heq
    obtain ⟨h₁,h₂,h₃⟩ := halves i hi j hj
    obtain ⟨h₄,h₅,h₆⟩ := halves i hi l hl
    obtain ⟨h₇,h₈⟩ := hT i hi j hj l hl heq
    rw [← h₁,← h₂,← h₄,← h₅] at h₇
    exact ⟨by linarith only [h₇],by linarith only [h₃,h₆,h₈]⟩
  have := Nat.find_min' hex hP
  omega

theorem four_zero {x y u v s t a b : ℤ}
    (h : (x-y)^2+(u-v)^2+((s-t)^2+(a-b)^2) ≤ 0) :
    x = y ∧ u = v ∧ s = t ∧ a = b := by
  have hh (p q : ℤ) (hpq : (p-q)^2 ≤ 0) : p = q := by
    by_contra hn
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).not_ge hpq
  have h₁ := sq_nonneg (x-y)
  have h₂ := sq_nonneg (u-v)
  have h₃ := sq_nonneg (s-t)
  have h₄ := sq_nonneg (a-b)
  exact ⟨hh _ _ (by omega),hh _ _ (by omega),hh _ _ (by omega),hh _ _ (by omega)⟩

theorem irrational_coefficients {w : ℝ} (hw : ¬∃ r : ℚ, (r : ℝ) = w)
    {a b c d : ℤ} (he : (a : ℝ)+2*b*w = (c : ℝ)+2*d*w) :
    a = c ∧ b = d := by
  by_cases hb : (b : ℝ) = d
  · have ha : (a : ℝ) = c := by rw [hb] at he; linarith
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have hn : (2 : ℝ)*(b-d) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hb)
  exact False.elim (hw ⟨((c : ℚ)-a)/(2*(b-d)),by
    push_cast
    apply (div_eq_iff hn).mpr
    linarith only [he]⟩)

/-- Extension of the rational average bound to real quadratic fields
with positive integral radicand congruent to 1 or 2 modulo 4. -/
theorem quadratic_average {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card ≤ 2)
    {r : ℤ} (hr : r%4 = 1 ∨ r%4 = 2)
    {w : ℝ} (hw : ¬∃ r : ℚ, (r : ℝ) = w) (hs : w^2 = (r : ℝ))
    (hfield : ∀ i j, ∃ a b : ℚ, p i j = a+b*w) :
    n^2+2*n ≤ 2*(∑ i, (univ.image (fun j ↦ dist (p i) (p j))).card) := by
  let d := fun i j ↦ dist (p i) (p j)
  choose A B hAB using hfield
  let q := fun z : Fin n × Fin 2 × Bool ↦ if z.2.2 then B z.1 z.2.1 else A z.1 z.2.1
  obtain ⟨D,hD,h⟩ := rational_common_multiple q
  choose F hF using h
  let X := fun i ↦ F (i,0,false)
  let Y := fun i ↦ F (i,1,false)
  let U := fun i ↦ F (i,0,true)
  let V := fun i ↦ F (i,1,true)
  have he (i : Fin n) (j : Fin 2) :
      (F (i,j,false) : ℝ) + (F (i,j,true) : ℝ)*w = (D : ℝ)*p i j := by
    have h₁ : (D : ℚ)*A i j = F (i,j,false) := hF (i,j,false)
    have h₂ : (D : ℚ)*B i j = F (i,j,true) := hF (i,j,true)
    have hx : (F (i,j,false) : ℝ) = (D : ℝ)*A i j := by exact_mod_cast h₁.symm
    have hy : (F (i,j,true) : ℝ) = (D : ℝ)*B i j := by exact_mod_cast h₂.symm
    rw [hx,hy,hAB]
    ring
  let R := fun i j ↦ (X i-X j)^2+(Y i-Y j)^2+r*((U i-U j)^2+(V i-V j)^2)
  let I := fun i j ↦ (X i-X j)*(U i-U j)+(Y i-Y j)*(V i-V j)
  have hsq (i j : Fin n) :
      (R i j : ℝ) + 2*(I i j : ℝ)*w = (D : ℝ)^2*(d i j)^2 := by
    have h₁ := he i 0
    have h₂ := he j 0
    have h₃ := he i 1
    have h₄ := he j 1
    unfold R I d X Y U V
    push_cast
    conv_rhs =>
      rw [dist_sq_coord, mul_add, ← mul_pow, ← mul_pow, mul_sub, mul_sub,
        ← h₁, ← h₂, ← h₃, ← h₄]
    rw [← hs]
    ring
  have ht (i j k : Fin n) (hjk : d i j = d i k) : R i j = R i k ∧ I i j = I i k :=
    irrational_coefficients hw (by rw [hsq,hsq,hjk])
  have hself (x y : Fin n) (hxy : x ≠ y) : d x x ≠ d x y := by
    unfold d
    rw [dist_self]
    exact (dist_pos.mpr (hp.ne hxy)).ne
  have hh := model_sum_bound d hq hself univ
    (by simpa using hn) (by
      intro S _ hsize
      obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
      refine radical_model S d hr X Y U V (fun i _ j _ k _ ↦ ht i j k) hi hj ?_
      by_contra! hsmall
      obtain ⟨h₁,h₂,h₃,h₄⟩ := four_zero hsmall
      have heq := hsq i j
      simp only [R,I,h₁,h₂,h₃,h₄,sub_self] at heq
      have hpos : 0 < (D : ℝ)^2*(d i j)^2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (dist_pos.mpr (hp.ne hij)).ne')
      apply hpos.ne'
      rw [← heq]
      norm_num)
  simpa only [card_univ,Fintype.card_fin] using hh

/-- No convexity assumption is needed for the average estimate.
The diagonal contributes one additional radius at each pin. -/
theorem average_no_three {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (hgen : ∀ i j k, i < j → j < k → ¬Collinear ℝ ({p i,p j,p k} : Set ℝ²))
    {r : ℤ} (hr : r%4 = 1 ∨ r%4 = 2)
    {w : ℝ} (hw : ¬∃ r : ℚ, (r : ℝ) = w) (hs : w^2 = (r : ℝ))
    (hfield : ∀ i j, ∃ a b : ℚ, p i j = a+b*w) :
    n^2 ≤ 2*(∑ i, {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard) := by
  have hq (x y : Fin n) (hxy : x ≠ y) :
      (univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card ≤ 2 := by
    apply at_most_two
    intro i j k hi hj hk hij hjk
    apply hgen i j k hij hjk
    apply (e654_collinear_perpBisector _ _ (hp.ne hxy)).subset
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hi).2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hj).2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hk).2
  have hh := quadratic_average hn p hp hq hr hw hs hfield
  simp_rw [diagonal_count p hp] at hh
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hh
  omega

/-- Choose the least positive integral square of a rational
multiple of the radical. Its radicand is squarefree. -/
theorem normalize_radical {u : ℝ} (hu : ¬∃ r : ℚ, (r : ℝ) = u)
    (hs : ∃ q : ℚ, u^2 = (q : ℝ)) :
    ∃ r : ℕ, 0 < r ∧ Squarefree r ∧ ∃ t : ℚ, t ≠ 0 ∧ ((t : ℝ)*u)^2 = r := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨D,hD,h⟩ := rational_common_multiple (fun _ : Unit ↦ q)
  obtain ⟨z,hz⟩ := h ()
  have h₀ : u ≠ 0 := fun h ↦ hu ⟨0,by simp [h]⟩
  have he : ((D : ℝ)*u)^2 = (D : ℝ)*z := by
    have hz' : (D : ℝ)*q = z := by exact_mod_cast hz
    rw [mul_pow,hq,← hz']
    ring
  have hpos : 0 < (D : ℤ)*z := by
    have hh : 0 < (D : ℝ)*z := by rw [← he]; positivity
    exact_mod_cast hh
  let P := fun r : ℕ ↦ 0 < r ∧ ∃ t : ℚ, t ≠ 0 ∧ ((t : ℝ)*u)^2 = r
  have hex : ∃ r, P r := by
    refine ⟨((D : ℤ)*z).toNat, by omega, D, by positivity, ?_⟩
    have hz' : (((D : ℤ)*z).toNat : ℤ) = D*z := Int.toNat_of_nonneg hpos.le
    have hz'' : (((D : ℤ)*z).toNat : ℝ) = (D : ℝ)*z := by exact_mod_cast hz'
    rw [Rat.cast_natCast,he,hz'']
  let r := Nat.find hex
  obtain ⟨hr,t,ht,hroot⟩ := Nat.find_spec hex
  change 0 < r at hr
  change ((t : ℝ)*u)^2 = r at hroot
  refine ⟨r, hr, ?_, t, ht, hroot⟩
  intro p hp
  obtain ⟨k,hk⟩ := hp
  have hp0 : 0 < p := by
    by_contra! h
    rw [show p = 0 by omega] at hk
    simp at hk
    omega
  have hk0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hk
    simp at hk
    omega
  have hsmall : P k := by
    refine ⟨hk0,t/p,div_ne_zero ht (by positivity),?_⟩
    have hp' : (p : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_mul_eq_mul_div,div_pow,hroot,hk]
    push_cast
    field_simp
  have hmin : r ≤ k := Nat.find_min' hex hsmall
  have hp' := (Nat.mul_le_mul_right_iff hk0).mp
    (show p*p*k ≤ 1*k by rw [← hk,one_mul]; exact hmin)
  have := Nat.le_mul_of_pos_left p hp0
  exact Nat.isUnit_iff.mpr (by omega)

/-- The remaining quadratic field has squarefree radicand 3 modulo 4. -/
theorem three_mod_four_obstruction {m : ℕ} (hm : 7 ≤ m) (p : Fin (2*m) → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (ha : (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card = m)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ m) :
    (∃ r : ℕ, Squarefree r ∧ r%4 = 3 ∧ ∃ w : ℝ,
    (¬∃ z : ℚ, (z : ℝ) = w) ∧ w^2 = (r : ℝ) ∧
    ∀ z k, ∃ a b : ℚ, p z k = a+b*w) := by
  obtain ⟨u,hn,hs,hfield⟩ := quadratic_obstruction hm p hp hc ha hbad
  obtain ⟨r,hr,hf,t,ht,hroot⟩ := normalize_radical hn hs
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hi : ¬∃ z : ℚ, (z : ℝ) = (t : ℝ)*u := by
    rintro ⟨z,hz⟩
    exact hn ⟨z/t,by push_cast; rw [hz,mul_div_cancel_left₀ _ ht']⟩
  have hc' (i : Fin (2*m)) (j : Fin 2) :
      ∃ a b : ℚ, p i j = a+b*((t : ℝ)*u) := by
    obtain ⟨a,b,h⟩ := hfield i j
    refine ⟨a,b/t,?_⟩
    push_cast
    rw [← mul_assoc,div_mul_cancel₀ _ ht',h]
  refine ⟨r,hf,?_,(t : ℝ)*u,hi,hroot,hc'⟩
  have hr0 : r%4 ≠ 0 := by
    intro h
    have hu := hf 2 (show 2*2 ∣ r from Nat.dvd_of_mod_eq_zero h)
    have := Nat.isUnit_iff.mp hu
    omega
  by_contra hn'
  have hres : (r : ℤ)%4 = 1 ∨ (r : ℤ)%4 = 2 := by omega
  have hh := quadratic_average (n := 2*m) (by omega) p hp (bisector_bound p hp hc) hres hi
    (by simpa using hroot) hc'
  have hu := sum_le_sum (s := univ) (fun i _ ↦ hbad i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hu
  linarith only [hm,hh,hu]

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ m hm hz p hp hc A B ha hbis hstep _
  by_contra! hbad
  obtain ⟨r,hf,hr,w,hi,hs,hfield⟩ :=
    three_mod_four_obstruction hm p hp hc ha hbad
  rcases (show r%8 = 3 ∨ r%8 = 7 by omega) with h | h
  · obtain ⟨i,hi'⟩ := h₁ m hm p hp hc ha hbis hstep r hf h w hi hs hfield
    exact (hbad i).not_gt hi'
  obtain ⟨i,hi'⟩ := h₂ m hm p hp hc ha hbis hstep r hf h w hi hs hfield
  exact (hbad i).not_gt hi'

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1_H1_R1
