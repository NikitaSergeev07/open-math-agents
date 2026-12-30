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
They certify a strict return in at most four steps. New general
exact inverse factor criterion and monotonicity identify the least
preimage of every positive x>=2. A least divergent start imposes a
reverse barrier on every future image: all eligible divisors below
the starting root, and larger deficits at that root, are forbidden.
The orbit is injective and strictly above its start after time zero.
New: arbitrary-depth coalescence minimum, exact two-inverse criterion,
bounded outer root, and uniform shifted-swap families (including
squares and triangular offsets).
Credit @TehCoesy #332829 for the periodic point helper. Two
remaining hypotheses are open.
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


/-- Exact inverse of the multiplication step. A positive image x = a * b
with b in the ceiling-root shell has the unique preimage a²-b
with ceiling root a. No primality or asymptotic assumptions. -/
theorem inverse_product200 (a b : ℕ) (hb : 0 < b) (hcap : b ≤ 2 * a-2) :
    g (a^2-b)=a * b := by
  have ha:0 < a:=by omega
  have E:a^2 = (a-1)^2+(2 * a-1):=by
    zify [show 1 ≤ a by omega,show 1 ≤ 2 * a by omega]
    ring
  have hB:b ≤ a^2:=by omega
  have hlo:(a-1)^2 < a^2-b:=by omega
  have hhi:a^2-b ≤ a^2:=Nat.sub_le _ _
  unfold g
  rw[csqrt_eq_of_between hlo hhi ha,Nat.sub_sub_self hB]

/-- Every positive image admits exactly the inverse factor form,
including imbalanced factorizations: all possible preimages are covered. -/
theorem inverse_iff200 (x y : ℕ) (hx : 0 < x) :
    g y = x ↔ ∃ a b:ℕ,0 < b ∧ b ≤ 2 * a-2 ∧ x = a * b ∧ y = a^2-b := by
  constructor
  · intro h
    let a:=csqrt y
    let b:=a^2-y
    have hy:0 < y:=by
      by_contra! H
      have hy0:y = 0:=by omega
      rw[hy0,g_zero] at h
      omega
    obtain ⟨hhi,hlo⟩:=csqrt_bounds y
    change y ≤ a^2 at hhi
    have hLo:(a-1)^2 < y:=hlo hy
    have ha:0 < a:=by
      by_contra! H
      have ha0:a = 0:=by omega
      rw[ha0] at hhi
      omega
    have E:a^2 = (a-1)^2+(2 * a-1):=by
      zify [show 1 ≤ a by omega,show 1 ≤ 2 * a by omega]
      ring
    change a * b = x at h
    have hb:0 < b:=by
      by_contra! H
      have hb0:b = 0:=by omega
      rw[hb0,Nat.mul_zero] at h
      omega
    exact ⟨a,b,hb,by dsimp[b];omega,h.symm,by dsimp[b];omega⟩
  · rintro ⟨a,b,hb,hcap,rfl,rfl⟩
    exact inverse_product200 a b hb hcap

/-- At fixed positive x, increasing the ceiling-root divisor decreases
the companion divisor and strictly increases the predecessor. -/
theorem inverse_order200 {a b c d:ℕ}
    (hb:0 < b)(hd:0 < d)(hab:b ≤ 2 * a-2)(hcd:d ≤ 2 * c-2)
    (hEq:a * b = c * d)(hac:a < c):a^2-b < c^2-d := by
  have hB:d < b:=by
    by_contra! H
    have I:=Nat.mul_lt_mul_of_pos_right hac hb
    have J:=Nat.mul_le_mul_left c H
    omega
  have hSq:=Nat.pow_lt_pow_left hac (by decide:2≠0)
  have hbA:b ≤ a^2:=by
    have ha:0 < a:=by omega
    have E:a^2 = (a-1)^2+(2 * a-1):=by
      zify [show 1 ≤ a by omega,show 1 ≤ 2 * a by omega]
      ring
    omega
  have hdC:d ≤ c^2:=by
    have hc:0 < c:=by omega
    have E:c^2 = (c-1)^2+(2 * c-1):=by
      zify [show 1 ≤ c by omega,show 1 ≤ 2 * c by omega]
      ring
    omega
  omega

/-- Every x ≥ 2 has a nonempty predecessor set, and its least element
corresponds exactly to its least eligible ceiling-root divisor. -/
theorem least_inverse200 (x:ℕ) (hx:2 ≤ x):
    ∃ a b:ℕ,0 < b ∧ b ≤ 2 * a-2 ∧ x = a * b ∧
      (∀ c d:ℕ,0 < d → d ≤ 2 * c-2 → x = c * d → a ≤ c) ∧
      g (a^2-b)=x ∧ (∀ y:ℕ,g y = x → a^2-b ≤ y) := by
  classical
  let P (a:ℕ):Prop:=∃ b:ℕ,0 < b ∧ b ≤ 2 * a-2 ∧ x = a * b
  have hP:∃ a:ℕ,P a:=⟨x,1,by omega,by omega,by simp⟩
  let a:=Nat.find hP
  obtain ⟨b,hb,hcap,hEq⟩:=Nat.find_spec hP
  have hMin:∀ c d:ℕ,0 < d → d ≤ 2 * c-2 → x = c * d → a ≤ c := by
    intro c d hd hD hC
    exact Nat.find_min' hP ⟨d,hd,hD,hC⟩
  refine ⟨a,b,hb,hcap,hEq,hMin,?_,?_⟩
  · rw[hEq]
    exact inverse_product200 a b hb hcap
  · intro y hy
    obtain ⟨c,d,hd,hD,hC,hyE⟩:=(inverse_iff200 x y (by omega)).mp hy
    have hAC:=hMin c d hd hD hC
    rcases hAC.eq_or_lt with E|hlt
    · have ha:0 < a:=by omega
      have hMul:a * b = a * d:=by rw[←hEq,E,←hC]
      have hbd:b = d:=Nat.eq_of_mul_eq_mul_left ha hMul
      rw[hyE,←E,←hbd]
    · rw[hyE]
      exact (inverse_order200 hb hd hcap hD (hEq.symm.trans hC) hlt).le

/-- Exact comparison with the starting shell. An eligible divisor
gives a smaller predecessor precisely when its root is smaller, or
when the root is unchanged and the companion deficit is larger. -/
theorem preimage_below_iff200 (m d a b:ℕ)(hm:10 < m)(hd:d ≤ m-2)
    (hb:0 < b)(hcap:b ≤ 2 * a-2):
    a^2-b < m^2-(m + d) ↔ a < m ∨ (a = m ∧ m + d < b) := by
  obtain ⟨hLo,_⟩:=starting_shell191 m d hm hd
  have ha:0 < a:=by omega
  have E:a^2 = (a-1)^2+(2 * a-1):=by
    zify [show 1 ≤ a by omega,show 1 ≤ 2 * a by omega]
    ring
  have hY:(a-1)^2 < a^2-b:=by omega
  have hN:m + d ≤ m^2:=by omega
  constructor
  · intro h
    have haM:a ≤ m:=by
      by_contra! H
      have I:=Nat.pow_le_pow_left (show m ≤ a-1 by omega) 2
      have J:m^2-(m + d) ≤ m^2:=Nat.sub_le _ _
      omega
    rcases haM.eq_or_lt with rfl|hlt
    · right
      exact ⟨rfl,by omega⟩
    · exact Or.inl hlt
  · rintro (hlt|⟨rfl,hb2⟩)
    · have I:=Nat.pow_le_pow_left (show a ≤ m-1 by omega) 2
      have J:a^2-b ≤ a^2:=Nat.sub_le _ _
      omega
    · omega

/-- A nonzero image admits a predecessor below the chosen starting
shell iff some eligible factorization passes that exact threshold. -/
theorem below_inverse_iff200 (m d x:ℕ) (hm:10 < m)(hd:d ≤ m-2)(hx:0 < x):
    (∃ y:ℕ,y < m^2-(m + d) ∧ g y = x) ↔
      ∃ a b:ℕ,0 < b ∧ b ≤ 2 * a-2 ∧ x = a * b ∧
        (a < m ∨ (a = m ∧ m + d < b)) := by
  constructor
  · rintro ⟨y,hy,hG⟩
    obtain ⟨a,b,hb,hcap,hEq,hyE⟩:=(inverse_iff200 x y hx).mp hG
    refine ⟨a,b,hb,hcap,hEq,(preimage_below_iff200 m d a b hm hd hb hcap).mp ?_⟩
    rw[←hyE]
    exact hy
  · rintro ⟨a,b,hb,hcap,hEq,hSmall⟩
    exact ⟨a^2-b,(preimage_below_iff200 m d a b hm hd hb hcap).mpr hSmall,
      (inverse_iff200 x _ hx).mpr ⟨a,b,hb,hcap,hEq,rfl⟩⟩


/-- Infinite triangular-gap family: the start itself has a strictly
smaller inverse, for d = j(j−1) even when d is a macroscopic fraction
of m. The direct near-square return test need not apply to this gap. -/
theorem triangular_inverse200 (m j:ℕ)(hj:4 ≤ j)(hm:10 < m)
    (hD:j*(j-1)+2 ≤ m):
    ∃ y:ℕ,y < m^2-(m + j*(j-1)) ∧ g y = m^2-(m + j*(j-1)) := by
  let d:=j*(j-1)
  let a:=m-j
  let b:=m + j-1
  have hd:d ≤ m-2:=by dsimp[d];omega
  have I:=Nat.mul_le_mul_left j (show 3 ≤ j-1 by omega)
  have J:3 * j + 1 ≤ m:=by omega
  have hjm:j ≤ m:=by omega
  have hb:0 < b:=by dsimp[b];omega
  have hcap:b ≤ 2 * a-2:=by dsimp[a,b];omega
  have hA:a < m:=by dsimp[a];omega
  obtain ⟨hLo,_⟩:=starting_shell191 m d hm hd
  have hN:m + d ≤ m^2:=by omega
  have hEq:m^2-(m + d)=a * b:=by
    dsimp[a,b,d]
    zify [show 1 ≤ j by omega,hjm,show 1 ≤ m + j by omega,show m + j*(j-1) ≤ m^2 by exact hN]
    ring
  have hPos:0 < m^2-(m + d):=by
    rw[hEq]
    exact Nat.mul_pos (by dsimp[a];omega) hb
  exact (below_inverse_iff200 m d _ hm hd hPos).mpr ⟨a,b,hb,hcap,hEq,Or.inl hA⟩

/-- Swap factors of the two first-image factors. If the exchanged
ceiling root becomes smaller, with a legal companion deficit, the
first image has a smaller alternative predecessor. -/
theorem factor_exchange200 (m d A B u v:ℕ)(hm:10 < m)(hd:d ≤ m-2)
    (hu:0 < u)(hv:0 < v)(hBA:B < A)(hM:m = A * u)(hD:m + d = B * v)
    (hcap:A * v ≤ 2*(B * u)-2):
    ∃ y:ℕ,y < m^2-(m + d) ∧ g y = g (m^2-(m + d)) := by
  obtain ⟨_,hG⟩:=starting_shell191 m d hm hd
  have hA:0 < A:=by omega
  have hB:0 < B:=by
    by_contra! h
    have E:B = 0:=by omega
    rw[E,Nat.zero_mul] at hD
    omega
  have hLt:B * u < m:=by rw[hM];exact Nat.mul_lt_mul_of_pos_right hBA hu
  have hEq:g (m^2-(m + d))=(B * u)*(A * v):=by
    calc
      _ = m*(m + d):=hG
      _ = (A * u)*(B * v):=congrArg₂ (·*·) hM hD
      _ = (B * u)*(A * v):=by ring
  have hPos:0 < g (m^2-(m + d)):=by rw[hEq];positivity
  exact (below_inverse_iff200 m d _ hm hd hPos).mpr
    ⟨B * u,A * v,Nat.mul_pos hA hv,hcap,hEq,Or.inl hLt⟩

/-- One explicit unbounded family of factor exchanges:
m divisible by four, its deficit divisible by three, and d ≤ (m−12)/8. -/
theorem four_three_exchange200 (m d:ℕ)(hm:10 < m)(hd:d ≤ m-2)
    (h4:4∣m)(h3:3∣m + d)(hGap:8 * d + 12 ≤ m):
    ∃ y:ℕ,y < m^2-(m + d) ∧ g y = g (m^2-(m + d)) := by
  obtain ⟨u,hu⟩:=h4
  obtain ⟨v,hv⟩:=h3
  exact factor_exchange200 m d 4 3 u v hm hd (by omega) (by omega)
    (by decide) hu hv (by omega)

/-- Every future image of a least unbounded start is subject to the
inverse barrier, not merely the images visited by its forward path. -/
private def ReverseBarrier200 (m d:ℕ):Prop :=
  ∀ t a b:ℕ,0 < b → b ≤ 2 * a-2 → g^[t] (m^2-(m + d))=a * b →
    m < a ∨ (a = m ∧ b ≤ m + d)

private def OrbitAbove200 (n:ℕ):Prop :=
  ∀ t:ℕ,0 < t → n < g^[t] n

/-- In particular, the original least start cannot itself factor
as a * b with balanced factors a ≤ b ≤ 2a−2. -/
theorem no_balanced_initial200 {m d a b:ℕ}(hm:10 < m)(hd:d ≤ m-2)
    (hb:0 < b)(hab:a ≤ b)(hcap:b ≤ 2 * a-2)
    (hEq:m^2-(m + d)=a * b)(hBarrier:ReverseBarrier200 m d):False := by
  have H:=hBarrier 0 a b hb hcap (by simpa using hEq)
  have I:m ≤ a:=by omega
  have J:=Nat.mul_le_mul I (I.trans hab)
  have hlt:m^2-(m+d) < m^2:=Nat.sub_lt (by positivity) (by omega)
  rw[←hEq,←pow_two] at J
  omega

private theorem prefix_bound200 (n t:ℕ):
    ∃ B:ℕ,∀ i:ℕ,i < t → g^[i] n ≤ B := by
  induction t with
  | zero=> exact ⟨0,by intros;omega⟩
  | succ t ih=> 
    obtain ⟨B,hB⟩:=ih
    refine ⟨max B (g^[t] n),fun i hi=> ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact (hB i hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Standard periodic-point argument, also used in peer #332829.
Here applied to any repeated pair of orbit indices. -/
private theorem repeated_bound200 {n i j:ℕ}(hij:i < j)(hEq:g^[i] n = g^[j] n):
    ∃ B:ℕ,∀ k:ℕ,g^[k] n ≤ B := by
  let p:=j-i
  let x:=g^[i] n
  have hp:0 < p:=by dsimp[p];omega
  have hPer:Function.IsPeriodicPt g p x := by
    change g^[p] (g^[i] n)=g^[i] n
    rw[←Function.iterate_add_apply,show p + i = j by dsimp[p];omega,hEq]
  obtain ⟨B,hB⟩:=prefix_bound200 x p
  have hBound:∃ B:ℕ,∀ k:ℕ,g^[k] x ≤ B := by
    refine ⟨B,fun k=> ?_⟩
    rw[←hPer.iterate_mod_apply k]
    exact hB _ (Nat.mod_lt _ hp)
  exact lift_bound191 n i hBound

private theorem next_bound200 (y:ℕ)(h:∃ B:ℕ,∀ k:ℕ,g^[k] y ≤ B):
    ∃ B:ℕ,∀ k:ℕ,g^[k] (g y) ≤ B := by
  obtain ⟨B,hB⟩:=h
  exact ⟨B,fun k=> by rw[←Function.iterate_succ_apply];exact hB (k + 1)⟩


/-- The minimum of the entire eventual-coalescence component, not just
the forward orbit or immediate predecessors. This permits certificates
with arbitrary reverse depth and arbitrary forward time. -/
private def ComponentMinimum201 (n : ℕ) : Prop :=
  ∀ y i j : ℕ, g^[i] y = g^[j] n → n ≤ y

theorem component_preimage201 {n y i j : ℕ}
    (hmin : ComponentMinimum201 n) (heq : g^[i] y = g^[j] n) : n ≤ y :=
  hmin y i j heq

/-- Exact depth-two reverse description, retaining all factorizations
of the intermediate predecessor, not only its least divisor. -/
theorem two_inverse_iff201 (m d x : ℕ) (hm : 10 < m) (hd : d ≤ m-2)
    (hx : 0 < x) :
    (∃ z : ℕ, z < m^2-(m+d) ∧ g^[2] z = x) ↔
      ∃ a b c e : ℕ, 0 < b ∧ b ≤ 2*a-2 ∧ x = a*b ∧
        0 < e ∧ e ≤ 2*c-2 ∧ a^2-b = c*e ∧
        (c < m ∨ (c = m ∧ m+d < e)) := by
  constructor
  · rintro ⟨z,hz,hG⟩
    change g (g z) = x at hG
    obtain ⟨a,b,hb,hcap,hX,hY⟩ := (inverse_iff200 x (g z) hx).mp hG
    have hg : 0 < g z := by
      by_contra! h
      rw [show g z = 0 by omega,g_zero] at hG
      omega
    obtain ⟨c,e,he,hce,hCE,hZ⟩ := (inverse_iff200 (g z) z hg).mp rfl
    refine ⟨a,b,c,e,hb,hcap,hX,he,hce,?_,?_⟩
    · exact hY.symm.trans hCE
    · apply (preimage_below_iff200 m d c e hm hd he hce).mp
      rwa [←hZ]
  · rintro ⟨a,b,c,e,hb,hcap,hX,he,hce,hCE,hSmall⟩
    refine ⟨c^2-e,(preimage_below_iff200 m d c e hm hd he hce).mpr hSmall,?_⟩
    change g (g (c^2-e)) = x
    rw [inverse_product200 c e he hce,←hCE,inverse_product200 a b hb hcap,←hX]

/-- Every depth-two escape admits a bounded first divisor. The sharper
square constraint limits the outer root by the original shell size. -/
theorem two_inverse_outer_bound201 {m d a b c e : ℕ}
    (hm : 10 < m) (hb : 0 < b) (hcap : b ≤ 2*a-2)
    (he : 0 < e) (hce : e ≤ 2*c-2)
    (hCE : a^2-b = c*e) (hSmall : c < m ∨ (c = m ∧ m+d < e)) :
    (a-1)^2 < 2*m*(m-1)+1 ∧ a ≤ 2*m := by
  have hc : c ≤ m := by omega
  have ha : 0 < a := by omega
  have hce2 : c*e ≤ 2*m*(m-1) := by
    have I : e ≤ 2*(m-1) := by omega
    have J := Nat.mul_le_mul hc I
    nlinarith
  have E : a^2 = (a-1)^2+(2*a-1) := by
    zify [show 1 ≤ a by omega,show 1 ≤ 2*a by omega]
    ring
  have H : (a-1)^2 < 2*m*(m-1)+1 := by omega
  refine ⟨H,?_⟩
  by_contra! h
  have Q : (2*m)^2 ≤ (a-1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have K : 2*m*(m-1)+1 ≤ (2*m)^2 := by
    zify [show 1 ≤ m by omega]
    nlinarith
  omega

/-- Swap the factors of the first image, then factor the larger
predecessor as a difference of squares with a signed offset.
The offset r is arbitrary, not just the square case r=0.
For d≤j and sufficient shell room, a second inverse falls strictly
below the start. This is a genuine two-inverse certificate even when
the actual immediate predecessor is already minimal. -/
theorem shifted_swap201 (m d j r : ℕ) (hm : 10 < m) (hd : d ≤ m-2)
    (hj : 0 < j) (hDj : d ≤ j) (hroom : 3*j+r+2 ≤ m+d)
    (hfactor : m+r*(m+d-j)=j^2) :
    ∃ z : ℕ, z < m^2-(m+d) ∧
      g^[2] z = g (m^2-(m+d)) := by
  let a := m+d
  let c := a-j
  let e := a+j+r
  have hja : j ≤ a := by dsimp[a];omega
  have hcap : m ≤ 2*a-2 := by dsimp[a];omega
  have hcE : c*e+m = a^2 := by
    dsimp[c,e]
    change m+r*(a-j)=j^2 at hfactor
    zify [hja] at hfactor ⊢
    nlinarith [hfactor]
  have hCE : a^2-m = c*e := by omega
  have he : 0 < e := by dsimp[e,a];omega
  have hce : e ≤ 2*c-2 := by dsimp[e,c,a];omega
  have hSmall : c < m ∨ (c = m ∧ m+d < e) := by
    dsimp[c,e,a]
    omega
  refine ⟨c^2-e,(preimage_below_iff200 m d c e hm hd he hce).mpr hSmall,?_⟩
  change g (g (c^2-e)) = g (m^2-(m+d))
  rw [inverse_product200 c e he hce,←hCE,
      inverse_product200 a m (by omega) hcap,
      inverse_product200 m (m+d) (by omega) (by omega)]
  exact Nat.mul_comm _ _

/-- All square-root starts m=j² with 0<d≤j (j≥4) have a depth-two
inverse certificate, uniformly without an upper bound on m. -/
theorem square_swap201 (j d : ℕ) (hj : 4 ≤ j) (hd : d ≤ j) :
    ∃ z : ℕ, z < (j^2)^2-(j^2+d) ∧
      g^[2] z = g ((j^2)^2-(j^2+d)) := by
  have hsq4 := Nat.mul_le_mul_right j hj
  have hsq : 3*j+2 ≤ j^2 := by nlinarith
  simpa using shifted_swap201 (j^2) d j 0 (by nlinarith)
    (by omega) (by omega) hd (by omega) (by ring)

/-- A second infinite family uses the offset r=1, with
2m+d=j(j+1), 0<d≤j and j≥8. -/
theorem triangular_swap201 (m d j : ℕ) (hj : 8 ≤ j) (hd : d ≤ j)
    (hEq : 2*m+d=j*(j+1)) :
    ∃ z : ℕ, z < m^2-(m+d) ∧
      g^[2] z = g (m^2-(m+d)) := by
  have hj8 := Nat.mul_le_mul_right j hj
  have hM : 4*j ≤ m := by nlinarith
  have hm : 10 < m := by omega
  have hroom : 3*j+3 ≤ m+d := by omega
  have hD : d ≤ m-2 := by omega
  apply shifted_swap201 m d j 1 hm hD (by omega) hd (by omega)
  simp only [one_mul]
  have hjA : j ≤ m+d := by omega
  zify [hjA] at hEq ⊢
  nlinarith [hEq]

/-- A two-parameter infinite family for every nonnegative offset r.
Take u≥4, v≤u, m=(r+1)u²+r(u-v), d=(r+1)v and j=(r+1)u.
All these expanding starts have explicit two-inverse escapes. -/
theorem offset_family201 (r u v : ℕ) (hu : 4 ≤ u) (hv : v ≤ u) :
    let m := (r+1)*u^2+r*(u-v)
    let d := (r+1)*v
    ∃ z : ℕ, z < m^2-(m+d) ∧ g^[2] z = g (m^2-(m+d)) := by
  dsimp only
  let m := (r+1)*u^2+r*(u-v)
  let d := (r+1)*v
  let j := (r+1)*u
  change ∃ z : ℕ, z < m^2-(m+d) ∧ g^[2] z = g (m^2-(m+d))
  have hU : 4*u ≤ u^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right u hu
  have hJ : 4*(r+1) ≤ j := by
    dsimp[j]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (r+1) hu
  have hM : 4*j ≤ m := by
    calc
      4*j = (r+1)*(4*u) := by dsimp[j];ring
      _ ≤ (r+1)*u^2 := Nat.mul_le_mul_left _ hU
      _ ≤ m := by dsimp[m];omega
  have hdj : d ≤ j := Nat.mul_le_mul_left _ hv
  have hm : 10 < m := by omega
  have hd : d ≤ m-2 := by omega
  have hroom : 3*j+r+2 ≤ m+d := by omega
  have hja : j ≤ m+d := by omega
  have hMid : (r+1)*m+r*d = j^2+r*j := by
    dsimp[m,d,j]
    zify [hv]
    ring
  apply shifted_swap201 m d j r hm hd (by omega) hdj hroom
  zify [hja] at hMid ⊢
  nlinarith [hMid]

/-- Any two-step certificate for any future image is incompatible
with minimality of the entire eventual-coalescence component. -/
theorem two_escape_not_minimal201 {n z t : ℕ} (hZ : z < n)
    (hG : g^[2] z = g^[t] n) (hmin : ComponentMinimum201 n) : False := by
  exact (not_le_of_gt hZ) (hmin z 2 t hG)

/-- Only the portions of the prior lower and upper expansion sectors
that evade the explicit screen remain. -/
def H1 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → 2 * d ≤ m →
    ¬ReturnScreen191 m d → ReverseBarrier200 m d →
    ComponentMinimum201 (m^2-(m+d)) →
    OrbitAbove200 (m^2-(m + d)) → Function.Injective (fun t:ℕ=> g^[t] (m^2-(m + d))) → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m + d)) ≤ B

def H2 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → m < 2 * d →
    ¬ReturnScreen191 m d → ReverseBarrier200 m d →
    ComponentMinimum201 (m^2-(m+d)) →
    OrbitAbove200 (m^2-(m + d)) → Function.Injective (fun t:ℕ=> g^[t] (m^2-(m + d))) → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m + d)) ≤ B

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
      have E : m^2 = (m-1)^2+(2 * m-1) := by
        zify [show 1 ≤ m by omega,show 1 ≤ 2 * m by omega]
        ring
      have hR : r ≤ 2 * m-2 := by dsimp [r];omega
      have hG : g n = m * r := rfl
      have hn : n = m^2-r := by dsimp [r];omega
      by_cases hLt : r < m
      · apply bound_of_step_bound
        apply ih
        rw [hG]
        have H:=Nat.mul_le_mul_left m (show r ≤ m-1 by omega)
        have I:m*(m-1)+m = m^2 := by
          zify [show 1 ≤ m by omega]
          ring
        omega
      · let d:=r-m
        have hD:d ≤ m-2 := by dsimp [d];omega
        have En:n = m^2-(m + d) := by dsimp [d];omega
        by_cases hS : ReturnScreen191 m d
        · obtain ⟨k,hk,hRet⟩:=screen_return191 m d hm hD hS
          rw [←En] at hRet
          exact lift_bound191 n k (ih _ hRet)
        · have hd3:3 ≤ d := by
            by_contra! hd
            exact hS (small_gap_screen191 m d hm (by omega))
          by_contra bad
          have hAbove:OrbitAbove200 (m^2-(m + d)):=by
            intro t ht
            rw[←En]
            by_contra! H
            rcases H.eq_or_lt with E|L
            · apply bad
              exact repeated_bound200 (i:=0) (j:=t) ht (by simpa using E.symm)
            · exact bad (lift_bound191 n t (ih _ L))
          have hInj:Function.Injective (fun t:ℕ=> g^[t] (m^2-(m + d))):=by
            intro i j hEq
            rw[←En] at hEq
            by_contra hNe
            rcases lt_or_gt_of_ne hNe with hlt|hgt
            · exact bad (repeated_bound200 hlt hEq)
            · exact bad (repeated_bound200 hgt hEq.symm)
          have hBarrier:ReverseBarrier200 m d:=by
            intro t a b hb hcap hEq
            by_contra! h
            have hAlt:a < m ∨ (a = m ∧ m + d < b):=by omega
            have H:=(preimage_below_iff200 m d a b hm hD hb hcap).mpr hAlt
            have hG:=inverse_product200 a b hb hcap
            rw[←En] at H hEq
            have hBB:=next_bound200 (a^2-b) (ih _ H)
            rw[hG,←hEq] at hBB
            exact bad (lift_bound191 n t hBB)
          have hMin : ComponentMinimum201 (m^2-(m+d)) := by
            intro y i j hEq
            rw [←En] at hEq ⊢
            by_contra! hY
            obtain ⟨B,hB⟩ := ih y hY
            have hTail : ∃ U : ℕ, ∀ k : ℕ, g^[k] (g^[j] n) ≤ U := by
              refine ⟨B,fun k => ?_⟩
              rw [←hEq,←Function.iterate_add_apply]
              exact hB (k+i)
            exact bad (lift_bound191 n j hTail)
          apply bad
          rw[En]
          by_cases hB:2 * d ≤ m
          · exact h1 m d hm hd3 hD hB hS hBarrier hMin hAbove hInj
          · exact h2 m d hm hd3 hD (by omega) hS hBarrier hMin hAbove hInj

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1.H2 :=
  fun h1 h2 n _ => all_bounded191 h1 h2 n
end OMA.R_oeis_a219960_R1_H2_R3
