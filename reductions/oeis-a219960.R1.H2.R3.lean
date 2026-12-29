import OMAReductions.R_oeis_a219960_R1
import Mathlib

/-
A219960: general near-square factor descent and exact carry return.
Source: OEIS A219960, Carl R. White (2012). Credit @vince-gonzalez
and @science-prince / #360984 for the accepted R1 and its finite
small-start/strict-descent proof. The helpers below rederive these
prerequisites. New: exact general even/odd factor-gap formulas,
arbitrary triangular-gap threshold, any balanced factorization of
either of the first two images, and top/next-multiple carry formulas.
They certify a strict return in at most four steps. The remaining
two hypotheses leave the unscreened expansion sector open.
-/
namespace OMA.R_oeis_a219960_R1_H2_R3
open OMA.S_oeis_a219960
private lemma g_zero : g 0 = 0 := by decide

private lemma g_iter_zero (k : ℕ) : g^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, g_zero]

private lemma bound_of_hits_zero (n t : ℕ) (h : g^[t] n = 0) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  have prefix_bound : ∀ u : ℕ, ∃ C : ℕ, ∀ i < u, g^[i] n ≤ C := by
    intro u
    induction u with
    | zero => exact ⟨0, by intro i hi; omega⟩
    | succ u ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (g^[u] n), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact le_trans (hC i hlt) (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨C, hC⟩ := prefix_bound t
  refine ⟨C, fun k => ?_⟩
  by_cases hk : k < t
  · exact hC k hk
  · have hzero : g^[k] n = 0 := by
      have hk' : k = (k - t) + t := by omega
      rw [hk', Function.iterate_add_apply, h, g_iter_zero]
    rw [hzero]
    exact Nat.zero_le C

private lemma bound_of_step_bound (n : ℕ)
    (h : ∃ B : ℕ, ∀ k : ℕ, g^[k] (g n) ≤ B) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max n B, fun k => ?_⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact le_trans (hB k) (le_max_right _ _)

private lemma csqrt_sq (m : ℕ) : csqrt (m ^ 2) = m := by
  have hsq : Nat.sqrt (m ^ 2) = m := by
    rw [sq]
    exact Nat.sqrt_eq m
  unfold csqrt
  rw [hsq]
  simp [sq]

private lemma g_sq (m : ℕ) : g (m ^ 2) = 0 := by
  unfold g
  rw [csqrt_sq]
  simp

private lemma csqrt_bounds (n : ℕ) :
    n ≤ csqrt n ^ 2 ∧ (0 < n → (csqrt n - 1) ^ 2 < n) := by
  set s := Nat.sqrt n
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  unfold csqrt
  by_cases hs : s * s = n
  · rw [if_pos hs]
    refine ⟨by nlinarith [sq s], fun hn => ?_⟩
    have hspos : 0 < s := by
      by_contra h0
      have : s = 0 := by omega
      rw [this] at hs
      omega
    have hsub : s - 1 + 1 = s := Nat.sub_add_cancel hspos
    nlinarith [sq (s - 1), sq s]
  · rw [if_neg hs]
    refine ⟨by nlinarith [sq (s + 1)], fun _ => ?_⟩
    have hlt : s * s < n := lt_of_le_of_ne h1 hs
    simpa [sq] using hlt

private lemma csqrt_eq_of_between {x m : ℕ} (hlo : (m - 1) ^ 2 < x)
    (hhi : x ≤ m ^ 2) (hm : 0 < m) : csqrt x = m := by
  rcases hhi.eq_or_lt with rfl | hlt
  · exact csqrt_sq m
  · have hs : Nat.sqrt x = m - 1 := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        have hlt2 : Nat.sqrt x * Nat.sqrt x < m * m :=
          lt_of_le_of_lt (Nat.sqrt_le x) (by simpa [sq] using hlt)
        by_contra hc
        have hmle : m ≤ Nat.sqrt x := by omega
        nlinarith
      · exact Nat.le_sqrt.mpr (by simpa [sq] using le_of_lt hlo)
    unfold csqrt
    rw [hs]
    have hne : (m - 1) * (m - 1) ≠ x := by
      nlinarith [sq (m - 1)]
    simp [hne, Nat.sub_add_cancel hm]

private def csqrtLoop : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, n => if n ≤ k * k then k else csqrtLoop fuel (k + 1) n

private lemma csqrtLoop_eq : ∀ (fuel k n : ℕ),
    (k = 0 ∨ (k - 1) ^ 2 < n) → n ≤ (k + fuel) ^ 2 → csqrtLoop fuel k n = csqrt n
  | 0, k, n, hlo, hhi => by
    simp only [csqrtLoop]
    rcases hlo with rfl | hlo
    · have hn0 : n = 0 := by simpa using hhi
      subst hn0
      decide
    · have hkpos : 0 < k := by
        by_contra hc
        have hk0 : k = 0 := by omega
        subst hk0
        have hn0 : n = 0 := by simpa using hhi
        omega
      exact (csqrt_eq_of_between hlo (by simpa using hhi) hkpos).symm
  | fuel + 1, k, n, hlo, hhi => by
    simp only [csqrtLoop]
    split_ifs with hle
    · rcases hlo with rfl | hlo
      · have hn0 : n = 0 := by simpa using hle
        subst hn0
        decide
      · have hkpos : 0 < k := by
          by_contra hc
          have hk0 : k = 0 := by omega
          subst hk0
          have hn0 : n = 0 := by simpa using hle
          omega
        exact (csqrt_eq_of_between hlo (by simpa [sq] using hle) hkpos).symm
    · apply csqrtLoop_eq fuel (k + 1) n
      · right
        simp only [Nat.add_sub_cancel]
        have : k * k < n := Nat.lt_of_not_ge hle
        simpa [sq] using this
      · have hkf : k + 1 + fuel = k + (fuel + 1) := by omega
        simpa [hkf] using hhi

private def gFast (n : ℕ) : ℕ :=
  let m := csqrtLoop 28 0 n
  m * (m ^ 2 - n)

private lemma gFast_eq (n : ℕ) (hn : n ≤ 784) : gFast n = g n := by
  have hc : csqrtLoop 28 0 n = csqrt n :=
    csqrtLoop_eq 28 0 n (Or.inl rfl) (by omega)
  unfold gFast g
  dsimp only
  rw [hc]

private def ok10 : ℕ → ℕ → Bool
  | 0, x => decide (x = 0)
  | fuel + 1, x => decide (x ≤ 784) && ok10 fuel (gFast x)

private lemma ok10_sound : ∀ (fuel x : ℕ), ok10 fuel x = true → g^[fuel] x = 0
  | 0, x, h => by simpa [ok10] using h
  | fuel + 1, x, h => by
    simp only [ok10, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, ← gFast_eq x h.1]
    exact ok10_sound fuel (gFast x) h.2

private lemma ok10_le_100 : ∀ n : Fin 101, ok10 10 n.val = true := by
  decide

private lemma bound_le_100 (n : ℕ) (hn : n ≤ 100) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B :=
  bound_of_hits_zero n 10 (ok10_sound 10 n (ok10_le_100 ⟨n, Nat.lt_succ_of_le hn⟩))

/-- Exact one-step formula for a product with an even near-square gap. -/
theorem even_product191 (a j : ℕ) (ha : 0 < a) (hj : j^2 ≤ a) :
    g (a*(a+2*j)) = (a+j)*j^2 := by
  have hlo : (a+j-1)^2 < a*(a+2*j) := by
    zify [show 1 ≤ a+j by omega] at *
    nlinarith only [ha,hj,show (0:ℤ) ≤ j by positivity]
  have hhi : a*(a+2*j) ≤ (a+j)^2 := by nlinarith only [Nat.zero_le (j^2)]
  have hc := csqrt_eq_of_between hlo hhi (show 0 < a+j by omega)
  unfold g
  rw [hc,show (a+j)^2=a*(a+2*j)+j^2 by ring,Nat.add_sub_cancel_left]

/-- An odd gap transforms into a triangular even gap. This is exact
rather than a continuous approximation to the ceiling square root. -/
theorem odd_product191 (a j : ℕ) (ha : 0 < a) (hj : j^2 < a) :
    g (a*(a+2*j+1)) = (a+j+1)*(a+(j+1)^2) := by
  have hlo : (a+j+1-1)^2 < a*(a+2*j+1) := by
    rw [Nat.add_sub_cancel]; nlinarith only [hj]
  have hhi : a*(a+2*j+1) ≤ (a+j+1)^2 := by nlinarith only [Nat.zero_le a,Nat.zero_le j,Nat.zero_le (j^2)]
  have hc := csqrt_eq_of_between hlo hhi (show 0 < a+j+1 by omega)
  unfold g
  rw [hc,show (a+j+1)^2=a*(a+2*j+1)+(a+(j+1)^2) by ring,Nat.add_sub_cancel_left]

private theorem triangular_exists191 (j : ℕ) : ∃ k : ℕ, 2*k=j*(j+1) := by
  induction j with
  | zero => exact ⟨0,by decide⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+j+1,?_⟩
    nlinarith only [hk]

private theorem triangular_ge191 (j k : ℕ) (hk : 2*k=j*(j+1)) : j ≤ k := by
  by_cases h : j=0
  · omega
  · have H:=Nat.mul_le_mul_left j (show 2 ≤ j+1 by omega)
    nlinarith only [H,hk]

/-- Exact two-step return from an odd gap when the new triangular gap
also lies in the even-product square-root regime. -/
theorem odd_product_two191 (a j k : ℕ) (ha:0 < a) (hj:j^2 < a)
    (hk:2*k=j*(j+1)) (hK:k^2 ≤ a+j+1) :
    g (g (a*(a+2*j+1)))=(a+j+1+k)*k^2 := by
  rw [odd_product191 a j ha hj]
  have E : a+(j+1)^2=(a+j+1)+2*k := by nlinarith only [hk]
  rw [E,even_product191 _ _ (by omega) hK]

/-- Elementary comparison: with z²+z+2 ≤ a, the square-root
output (a+z)z² is strictly below the preceding square. -/
theorem even_below191 (a j : ℕ) (ha:0 < a) (hj:j^2+j+2 ≤ a) :
    g (a*(a+2*j)) < (a-1)^2 := by
  rw [even_product191 a j ha (by omega)]
  have H := Nat.mul_le_mul_left (a+j) hj
  zify [show 1 ≤ a by omega] at H ⊢
  nlinarith only [H,show (0:ℤ) ≤ j by positivity,show (0:ℤ) ≤ (j:ℤ)^2 by positivity]

/-- Odd gap j gives triangular number k=j(j+1)/2.
The quartic threshold arises because two square-root steps are needed. -/
theorem odd_below191 (a j k : ℕ) (ha:0 < a) (hk:2*k=j*(j+1))
    (hB:k^2+k+j+3 ≤ a) :
    g (g (a*(a+2*j+1))) < (a-1)^2 := by
  have hj:=triangular_ge191 j k hk
  have hJ:=Nat.pow_le_pow_left hj 2
  have hjA : j^2 < a := by omega
  rw [odd_product_two191 a j k ha hjA hk (by omega)]
  have H := Nat.mul_le_mul_left (a+j+1+k) hB
  zify [show 1 ≤ a by omega] at H ⊢
  nlinarith only [H,show (0:ℤ) ≤ j by positivity,show (0:ℤ) ≤ k by positivity,
    show (0:ℤ) ≤ (j:ℤ)^2 by positivity,show (0:ℤ) ≤ (k:ℤ)^2 by positivity,
    show (0:ℤ) ≤ (j:ℤ)*k by positivity]

/-- More broadly a balanced factorization near ANY square with lower
factor ≥m and upper factor ≤ 2m descends below (m−1)²,
provided the squared half-gap is at most m/8. -/
theorem short_even191 (m a j : ℕ) (hm:10 < m) (ha:m ≤ a)
    (hU:a+2*j ≤ 2*m) (hj:8*j^2 ≤ m) :
    g (a*(a+2*j)) < (m-1)^2 := by
  rw [even_product191 a j (by omega) (by omega)]
  have H := Nat.mul_le_mul_left (a+j) hj
  have I := Nat.mul_le_mul_right m (show a+j ≤ 2*m by omega)
  zify [show 1 ≤ m by omega] at H I hm ⊢
  nlinarith only [H,I,hm,show (0:ℤ) ≤ ((m:ℤ)-11)^2 by positivity]

/-- The analogous quartic threshold for an odd gap of a balanced
factorization. -/
theorem short_odd191 (m a j k : ℕ) (hm:10 < m) (ha:m ≤ a)
    (hU:a+2*j+1 ≤ 2*m) (hk:2*k=j*(j+1)) (hK:8*k^2 ≤ m) :
    g (g (a*(a+2*j+1))) < (m-1)^2 := by
  have hj:=triangular_ge191 j k hk
  have hJ:=Nat.pow_le_pow_left hj 2
  have hK0:k ≤ m := by
    have H:k ≤ k^2 := by cases k <;> simp [pow_succ]
    omega
  rw [odd_product_two191 a j k (by omega) (by omega) hk (by omega)]
  have H:=Nat.mul_le_mul_left (a+j+1+k) hK
  have I:=Nat.mul_le_mul_right m (show a+j+1+k ≤ 3*m by omega)
  zify [show 1 ≤ m by omega] at H I hm ⊢
  nlinarith only [H,I,hm,show (0:ℤ) ≤ ((m:ℤ)-11)^2 by positivity]

/-- Screen using any bounded-close factorization of an image,
not necessarily the factors from the preceding ceiling square root. -/
private def NearFactor191 (m x : ℕ) : Prop :=
  (∃ a j:ℕ,m ≤ a ∧ a+2*j ≤ 2*m ∧ x=a*(a+2*j) ∧ 8*j^2 ≤ m) ∨
  (∃ a j k:ℕ,m ≤ a ∧ a+2*j+1 ≤ 2*m ∧ x=a*(a+2*j+1) ∧
    2*k=j*(j+1) ∧ 8*k^2 ≤ m)

theorem near_factor_returns191 (m x : ℕ) (hm:10 < m)(h:NearFactor191 m x) :
    ∃ k:ℕ, k ≤ 2 ∧ g^[k] x < (m-1)^2 := by
  rcases h with ⟨a,j,ha,hU,rfl,hj⟩|⟨a,j,k,ha,hU,rfl,hk,hK⟩
  · exact ⟨1,by decide,by simpa using short_even191 m a j hm ha hU hj⟩
  · exact ⟨2,by decide,by simpa [Function.iterate_succ_apply] using short_odd191 m a j k hm ha hU hk hK⟩

/-- Exact top multiple of m in the square-root shell m+h:
the carry floor(h²/m) permits much wider factor gaps. -/
theorem upper_multiple191 (m d h : ℕ) (hm:0 < m) (hd:d=2*h+h^2/m) :
    g (m*(m+d))=(m+h)*(h^2%m) := by
  let s:=h^2%m
  have hs:s < m := Nat.mod_lt _ hm
  have H:=Nat.mod_add_div (h^2) m
  have E:(m+h)^2=m*(m+d)+s := by
    dsimp [s]
    nlinarith only [congrArg (fun z:ℕ=>m*z) hd,H]
  have hlo:(m+h-1)^2 < m*(m+d) := by
    zify [show 1 ≤ m+h by omega] at *
    nlinarith only [E,hm,hs,show (0:ℤ) ≤ h by positivity]
  have hhi:m*(m+d) ≤ (m+h)^2 := by omega
  unfold g
  rw [csqrt_eq_of_between hlo hhi (show 0 < m+h by omega),E,Nat.add_sub_cancel_left]

/-- A carry-based return condition: if the remainder of h² modulo m
is small enough, the top multiple returns below the preceding square,
even for a root increment h far larger than sqrt(m). -/
theorem upper_multiple_below191 (m d h : ℕ) (hm:0 < m) (hd:d=2*h+h^2/m)
    (hs:h^2%m+h+2 ≤ m) :
    g (m*(m+d)) < (m-1)^2 := by
  rw [upper_multiple191 m d h hm hd]
  have H:=Nat.mul_le_mul_left (m+h) hs
  zify [show 1 ≤ m by omega] at H ⊢
  nlinarith only [H,show (0:ℤ) ≤ h by positivity,show (0:ℤ) ≤ (h:ℤ)^2 by positivity]

/-- The second-from-top multiple of m in the same shell has image
(m+h)(m+s), where s=h² mod m. Thus any sufficiently close secondary
factorization gives a return even when the first gap is enormous. -/
theorem next_multiple191 (m d h : ℕ) (hm:0 < m) (hh:0 < h)
    (hd:d+1=2*h+h^2/m) :
    g (m*(m+d))=(m+h)*(m+h^2%m) := by
  let s:=h^2%m
  have hs:s < m := Nat.mod_lt _ hm
  have H:=Nat.mod_add_div (h^2) m
  have E:(m+h)^2=m*(m+d)+(m+s) := by
    dsimp [s]
    nlinarith only [congrArg (fun z:ℕ=>m*z) hd,H]
  have hlo:(m+h-1)^2 < m*(m+d) := by
    zify [show 1 ≤ m+h by omega] at *
    nlinarith only [E,hm,hh,hs]
  have hhi:m*(m+d) ≤ (m+h)^2 := by omega
  unfold g
  rw [csqrt_eq_of_between hlo hhi (show 0 < m+h by omega),E,Nat.add_sub_cancel_left]

theorem next_multiple_returns191 (m d h:ℕ) (hm:10 < m) (hh:0 < h)
    (hd:d+1=2*h+h^2/m)
    (hNear:NearFactor191 m ((m+h)*(m+h^2%m))) :
    ∃ k:ℕ,k ≤ 3 ∧ g^[k] (m*(m+d)) < (m-1)^2 := by
  obtain ⟨k,hk,hL⟩:=near_factor_returns191 m _ hm hNear
  refine ⟨k+1,by omega,?_⟩
  rw [Function.iterate_succ_apply,next_multiple191 m d h (by omega) hh hd]
  exact hL
/-- Uniform upper bound on the new root when the original factor
ratio is below two. -/
private theorem half_root_bound191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ m-2) :
    csqrt (m*(m+d)) ≤ m+m/2 := by
  let x:=m*(m+d)
  let c:=csqrt x
  have hx : 0 < x := by dsimp [x]; positivity
  have hUpper : x ≤ (m+m/2)^2 := by
    have H := Nat.mul_le_mul_left m (show m+d ≤ 2*m-2 by omega)
    have hM : m*(2*m-2) ≤ (m+m/2)^2 := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, m=2*j∨m=2*j+1 := ⟨m/2,by omega⟩
      rcases hj with E|E
      · rw [E,show (2*j)/2=j by omega]
        zify [show 2 ≤ 2*(2*j) by omega]
        nlinarith only [show (0:ℤ) ≤ j by positivity,show (0:ℤ) ≤ (j:ℤ)^2 by positivity]
      · rw [E,show (2*j+1)/2=j by omega]
        zify [show 2 ≤ 2*(2*j+1) by omega]
        nlinarith only [show (0:ℤ) ≤ j by positivity,show (0:ℤ) ≤ (j:ℤ)^2 by positivity]
    exact H.trans hM
  have hPrev : (c-1)^2 < x := (csqrt_bounds x).2 hx
  by_contra! h
  have H := Nat.pow_le_pow_left (show m+m/2 ≤ c-1 by dsimp [c,x];omega) 2
  exact hPrev.not_ge (hUpper.trans H)

/-- Complete carry classification for the second iterate of an initially
 expanding state. There are exactly three possible carry levels z=0,1,2.
 The first is necessary for any strict two-step return. -/
theorem full_carry191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ m-2) :
    let h:=csqrt (m*(m+d))-m
    let s:=h^2%m
    let z:=2*h+h^2/m-d
    h ≤ m/2 ∧ d+z=2*h+h^2/m ∧ z ≤ 2 ∧
    g (m*(m+d))=(m+h)*(m*z+s) ∧
    (g (m*(m+d)) < m^2-(m+d) ↔ z=0 ∧ (m+h)*s < m^2-(m+d)) := by
  dsimp only
  let x:=m*(m+d)
  let b:=csqrt x
  let h:=b-m
  let s:=h^2%m
  let z:=2*h+h^2/m-d
  change h ≤ m/2 ∧ d+z=2*h+h^2/m ∧ z ≤ 2 ∧ g x=(m+h)*(m*z+s) ∧ _
  have hx:0 < x := by dsimp [x]; positivity
  have hb : x ≤ b^2 := (csqrt_bounds x).1
  have hPrev : (b-1)^2 < x := (csqrt_bounds x).2 hx
  have hmb:m ≤ b := by
    by_contra! H
    have I:=Nat.pow_lt_pow_left H (by decide:2≠0)
    dsimp [x] at hb
    nlinarith only [hb,I,Nat.zero_le (m*d)]
  have hbE:b=m+h := by dsimp [h];omega
  have hh:h ≤ m/2 := by have H := half_root_bound191 m d hm hd; change b ≤ m+m/2 at H;omega
  have hS:s < m := Nat.mod_lt _ (by omega)
  have hDiv:h^2=s+m*(h^2/m) := (Nat.mod_add_div _ _).symm
  have hD:d ≤ 2*h+h^2/m := by
    by_contra! H
    have I:=Nat.mul_le_mul_left m (show 2*h+h^2/m+1 ≤ d by omega)
    rw [hbE] at hb
    dsimp [x] at hb
    nlinarith only [I,hb,hDiv,hS]
  have hZ:d+z=2*h+h^2/m := by dsimp [z];omega
  have hEq:b^2=x+(m*z+s) := by
    rw [hbE]
    dsimp [x]
    nlinarith only [congrArg (fun q:ℕ=>m*q) hZ,hDiv]
  have hDef : m*z+s < 2*b-1 := by
    have E:b^2=(b-1)^2+(2*b-1) := by
      zify [show 1 ≤ b by omega,show 1 ≤ 2*b by omega]
      ring
    omega
  have hz:z ≤ 2 := by
    by_contra! H
    have I:=Nat.mul_le_mul_left m (show 3 ≤ z by omega)
    have J:2*(m/2) ≤ m := by omega
    omega
  have hG:g x=(m+h)*(m*z+s) := by
    unfold g
    change b*(b^2-x)=_
    rw [hEq,Nat.add_sub_cancel_left,hbE]
  refine ⟨hh,hZ,hz,hG,?_⟩
  have hh' : g x < m^2-(m+d) ↔ z=0 ∧ (m+h)*s < m^2-(m+d) := by
    rw [hG]
    constructor
    · intro H
      have hz0:z=0 := by
        by_contra hZ0
        have I:=Nat.mul_le_mul_left m (show 1 ≤ z by omega)
        have J:=Nat.mul_le_mul (show m ≤ m+h by omega) (show m ≤ m*z+s by omega)
        have E:m^2-(m+d) ≤ m*m:=by rw [pow_two];exact Nat.sub_le _ _
        nlinarith only [H,J,E]
      exact ⟨hz0,by simpa [hz0] using H⟩
    · rintro ⟨hz0,H⟩
      simpa [hz0] using H
  exact hh'

/-- Exact arithmetic characterization of every strict two-step return
from the expanding core, not only the sufficient near-diagonal bands. -/
theorem two_step_iff191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ m-2) :
    g (m*(m+d)) < m^2-(m+d) ↔
      ∃ h:ℕ,d=2*h+h^2/m ∧ (m+h)*(h^2%m) < m^2-(m+d) := by
  constructor
  · intro H
    obtain ⟨hh,hZ,hz,hG,hI⟩:=full_carry191 m d hm hd
    let h:=csqrt (m*(m+d))-m
    let z:=2*h+h^2/m-d
    change d+z=2*h+h^2/m at hZ
    change g (m*(m+d)) < m^2-(m+d) ↔ z=0 ∧ (m+h)*(h^2%m) < m^2-(m+d) at hI
    obtain ⟨hz0,H0⟩:=hI.mp H
    exact ⟨h,by omega,H0⟩
  · rintro ⟨h,hD,H⟩
    rwa [upper_multiple191 m d h (by omega) hD]
/-- Explicit arithmetic screen containing three kinds of return:
small original factor gaps, top-multiple carries, and any balanced
factorization of either of the first two images. -/
private def ReturnScreen191 (m d : ℕ) : Prop :=
  (∃ j : ℕ, d=2*j ∧ j^2+j+2 ≤ m) ∨
  (∃ j k : ℕ, d=2*j+1 ∧ 2*k=j*(j+1) ∧ k^2+k+j+3 ≤ m) ∨
  (∃ h : ℕ, d=2*h+h^2/m ∧ (m+h)*(h^2%m) < m^2-(m+d)) ∨
  NearFactor191 m (m*(m+d)) ∨ NearFactor191 m (g (m*(m+d)))

private theorem starting_shell191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ m-2) :
    (m-1)^2 < m^2-(m+d) ∧ g (m^2-(m+d)) = m*(m+d) := by
  have E : m^2 = (m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hr : m+d ≤ m^2 := by omega
  have hlo : (m-1)^2 < m^2-(m+d) := by omega
  have hhi : m^2-(m+d) ≤ m^2 := Nat.sub_le _ _
  have hc := csqrt_eq_of_between hlo hhi (show 0 < m by omega)
  refine ⟨hlo,?_⟩
  unfold g
  rw [hc,Nat.sub_sub_self hr]

/-- Every state selected by the screen returns strictly below its own
starting value in at most four steps. The screen does not use any
assumption about boundedness of future orbits. -/
theorem screen_return191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ m-2)
    (h : ReturnScreen191 m d) :
    ∃ k : ℕ, k ≤ 4 ∧ g^[k] (m^2-(m+d)) < m^2-(m+d) := by
  let n:=m^2-(m+d)
  obtain ⟨hlo,hG⟩:=starting_shell191 m d hm hd
  change (m-1)^2 < n at hlo
  change g n=m*(m+d) at hG
  rcases h with ⟨j,rfl,hj⟩|⟨j,k,rfl,hk,hB⟩|⟨h,hh,hs⟩|h|h
  · refine ⟨2,by decide,?_⟩
    change g (g n) < n
    rw [hG]
    exact (even_below191 m j (by omega) hj).trans hlo
  · refine ⟨3,by decide,?_⟩
    change g (g (g n)) < n
    rw [hG]
    exact (odd_below191 m j k (by omega) hk hB).trans hlo
  · refine ⟨2,by decide,?_⟩
    change g (g n) < n
    rw [hG]
    rw [upper_multiple191 m d h (by omega) hh]
    exact hs
  · obtain ⟨k,hk,hR⟩:=near_factor_returns191 m _ hm h
    refine ⟨k+1,by omega,?_⟩
    rw [Function.iterate_succ_apply,hG]
    exact hR.trans hlo
  · obtain ⟨k,hk,hR⟩:=near_factor_returns191 m _ hm h
    refine ⟨k+2,by omega,?_⟩
    rw [Function.iterate_add_apply]
    change g^[k] (g (g n)) < n
    rw [hG]
    exact hR.trans hlo

private theorem lift_bound191 (n t : ℕ)
    (h : ∃ B : ℕ, ∀ k : ℕ, g^[k] (g^[t] n) ≤ B) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  induction t generalizing n with
  | zero => simpa using h
  | succ t ih =>
    apply bound_of_step_bound
    apply ih
    rwa [Function.iterate_succ_apply] at h

private theorem small_gap_screen191 (m d : ℕ) (hm : 10 < m) (hd : d ≤ 2) :
    ReturnScreen191 m d := by
  interval_cases d
  · exact Or.inl ⟨0,by decide,by omega⟩
  · exact Or.inr (Or.inl ⟨0,0,by decide,by decide,by omega⟩)
  · exact Or.inl ⟨1,by decide,by omega⟩

/-- Only the portions of the prior lower and upper expansion sectors
that evade the explicit screen remain. -/
def H1 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → 2*d ≤ m →
    ¬ReturnScreen191 m d → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m+d)) ≤ B

def H2 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → m < 2*d →
    ¬ReturnScreen191 m d → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m+d)) ≤ B

theorem all_bounded191 (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 100
    · exact bound_le_100 n hsmall
    · let m:=csqrt n
      let r:=m^2-n
      obtain ⟨hhi,hlo⟩:=csqrt_bounds n
      change n ≤ m^2 at hhi
      have hPos : 0 < n := by omega
      have hLo : (m-1)^2 < n := hlo hPos
      have hm : 10 < m := by
        by_contra! h
        have H:=Nat.pow_le_pow_left h 2
        norm_num at H
        omega
      have E : m^2=(m-1)^2+(2*m-1) := by
        zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
        ring
      have hR : r ≤ 2*m-2 := by dsimp [r];omega
      have hG : g n=m*r := rfl
      have hn : n=m^2-r := by dsimp [r];omega
      by_cases hLt : r < m
      · apply bound_of_step_bound
        apply ih
        rw [hG]
        have H:=Nat.mul_le_mul_left m (show r ≤ m-1 by omega)
        have I:m*(m-1)+m=m^2 := by
          zify [show 1 ≤ m by omega]
          ring
        omega
      · let d:=r-m
        have hD:d ≤ m-2 := by dsimp [d];omega
        have En:n=m^2-(m+d) := by dsimp [d];omega
        by_cases hS : ReturnScreen191 m d
        · obtain ⟨k,hk,hRet⟩:=screen_return191 m d hm hD hS
          rw [←En] at hRet
          exact lift_bound191 n k (ih _ hRet)
        · have hd3:3 ≤ d := by
            by_contra! hd
            exact hS (small_gap_screen191 m d hm (by omega))
          rw [En]
          by_cases hB : 2*d ≤ m
          · exact h1 m d hm hd3 hD hB hS
          · exact h2 m d hm hd3 hD (by omega) hS

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1.H2 :=
  fun h1 h2 n _ => all_bounded191 h1 h2 n
end OMA.R_oeis_a219960_R1_H2_R3
