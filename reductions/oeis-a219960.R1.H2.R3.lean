import OMAReductions.R_oeis_a219960_R1
import Mathlib

/-
A219960: general near-square factor descent and exact carry return.
R236: a second consecutive no-new-prime image is three-full, and a third additionally forbids valuation exactly four. A surviving no-new step from any j-full source must have a prime (j+1)st power in its ceiling root; in particular a cube at the second step and a fourth power at the third. Multiplicative exponent representation and exact integer counting give at most 42 floor(cube root N) double visits and 5 floor(cube root N) triple visits at height N; a no-new stretch below N has length at most 5 floor(cube root N)+3. No unconditional divergence or termination claim.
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
New: exact primitive additive triple lifts, local height bound, and
eventual escape of every injective orbit from any prescribed finite
height. For the arithmetic implication use the classical rational
S-unit theorem (Evertse, Gyorý, Stewart, Tijdeman, On S-unit equations in two unknowns,
https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/bf01393743.pdf).
The S-unit height input is explicit and not formalized as an axiom;
the elementary reduction is fully formal. The special set {2,3}
is handled unconditionally by congruences modulo 8 and factoring
a difference of squares. Every sufficiently late adjacent pair
of an injective orbit contains a prime greater than three.
New: exact primitive-height classification over {2,p}, p odd prime,
by elementary odd-factor quotients and difference of squares. A
large nonterminal pair supported on {2,p} requires a Mersenne prime p,
input p times a power of two, output a power of two. Two such sparse
pairs cannot be consecutive; every two consecutive late adjacent
pairs in an injective orbit contain a pair with two distinct odd primes.
New: the sharp uniform growth cap 5g(x) <= 12x, explicit least
predecessor of any positive prime power, and strict return whenever
a first image is a prime power. Except image 2, the second iterate is
also strictly below the predecessor. The remaining counterexample
start cannot have a prime-power first image. Sparse Mersenne returns descend in both one and two steps; thus consecutive dense pairs occur arbitrarily late in every injective orbit (otherwise alternating sparse returns would strictly decrease indefinitely).
New: exact prime support transport (new primes are the symmetric
difference of the root and deficit prime sets), radical divisibility,
and the exact gcd identity gcd(x,g(x))=gcd(x,csqrt(x)^3), extended
to arbitrary windows. A nonterminal step with no new prime must
have nonsquarefree root and nonsquarefree primitive C; in an
expanding step both factors share a radical R and their reduced
parts T,U satisfy T<U<2T. Equal prime support with squarefree
primitive A forces exactly x=2, with image 4 and then zero. These necessary restrictions are now
available along every hypothetical injective trajectory. New: joint radical divisibility in the primitive triple for no-new and equal-support steps. Equal support with cube-free primitive A forces exactly 2→4→0. If a positive deficit is at least one full integer below half its root, the second iterate is strictly smaller; retaining prime support resolves both boundary gaps as well. If the root repeated part is a prime power and all other root primes are large, a no-new step strictly returns in two iterates.
 R217: if the reduced C divides D, the shell forces D=C, B=1 and a square image. Every nonterminal no-new-prime step therefore has a prime p with positive D valuation, C valuation greater by at least two and an even valuation difference; in particular p³ divides C. This excludes the entire cube-free denominator branch without equal support. At the deficient prime the actual next iterate has valuation at least twice the current valuation plus one; the universal growth cap then forces a distinct prime with strictly decreasing valuation. R226: a uniform state-space sparsity bound for steps with no
new prime. Write the ceiling root m=c²*s with s squarefree. The deficit
is a positive multiple rad(m)*v, and v≤2*c² since s≤rad(m). When m≤M≤T²,
the pair (s,v) is encoded by j=(s-1)*2*c²+(v-1)<2*M, and c≤T.
The explicit decoding rectangle has at most 2*M*T entries. Consequently
at fourth-power height k^4 there are at most 2*k³ such positive steps.
This proves their natural density is zero over all starting integers,
in rational-threshold form. Injectivity transports the count to visits
of a hypothetical unbounded orbit below any fixed height, not to a
density statement in orbit time. R230: no-new-prime images are powerful,
since each prime divides both root and deficit. Prove the classical
square times cube representation and a self-contained elementary
bound of 6*sqrt(N) for the number of positive a²*b³≤N, by splitting
b<4 versus b≥4 and encoding b/4 and b%4. The latter count decreases
to N/64 with four choices of remainder. In an injective orbit, map
no-new-prime visits below N to distinct powerful images below
floor(12*N/5). Thus the number of visits is at most
6*sqrt(floor(12*N/5)), improving the previous O(N^(3/4)) bound
for orbits to O(sqrt(N)); a no-new-prime stretch of length k
below N satisfies 5*k²≤432*N. The classical powerful-number
representation is not claimed new; its dynamical application is
the reduction here. The boundedness conjecture remains open. -/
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

/-- Every positive nonterminal step has a primitive additive triple.
The normalized height is at least half the ceiling root, and all
three entries divide either the input or the output or the square
of an output divisor. In particular every prime of the normalized
triple divides the product of two consecutive orbit entries. -/
theorem primitive_step204 (x : ℕ) (hx : 0 < x) (hg : 0 < g x) :
    ∃ m D A B C : ℕ,
      0 < m ∧ 0 < D ∧ 0 < A ∧ 0 < B ∧ A.Coprime B ∧ A+B=C ∧
      x=D*A ∧ m^2=D*C ∧ g x=m*(D*B) ∧ D*B ≤ 2*m-2 ∧
      m*B < 2*C ∧ x < (2*C)^2 ∧
      (∀ p : ℕ, p.Prime → (p∣A ∨ p∣B ∨ p∣C) → p ∣ x*g x) := by
  let m := csqrt x
  let b := m^2-x
  have hm : 0 < m := by
    have H := (csqrt_bounds x).1
    by_contra! h
    have E : m = 0 := by omega
    change x ≤ m^2 at H
    rw [E] at H
    simp at H
    omega
  have hhi : x ≤ m^2 := (csqrt_bounds x).1
  have hlo : (m-1)^2 < x := (csqrt_bounds x).2 hx
  have hG : g x = m*b := rfl
  have hb : 0 < b := by
    by_contra! H
    have E : b=0 := by omega
    rw [hG,E,Nat.mul_zero] at hg
    omega
  have hsum : x+b=m^2 := by dsimp [b];omega
  have E : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hcap : b ≤ 2*m-2 := by omega
  let D := Nat.gcd x b
  let A := x/D
  let B := b/D
  let C := A+B
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ hx
  have hXA : D*A=x := by
    dsimp [A,D]
    rw [Nat.mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hBB : D*B=b := by
    dsimp [B,D]
    rw [Nat.mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hA : 0 < A := Nat.pos_of_ne_zero (fun E => by
    rw [E,Nat.mul_zero] at hXA
    omega)
  have hB : 0 < B := Nat.pos_of_ne_zero (fun E => by
    rw [E,Nat.mul_zero] at hBB
    omega)
  have hC : 0 < C := by dsimp [C];omega
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hD
  have hMC : m^2=D*C := by
    dsimp [C]
    rw [Nat.mul_add,hXA,hBB,hsum]
  have hcap' : D*B ≤ 2*m-2 := by rwa [hBB]
  have hlt : m*B < 2*C := by
    by_contra! H
    have J := Nat.mul_le_mul_right m H
    have K := Nat.mul_le_mul_right C hcap'
    have L : (D*B)*C=m^2*B := by rw [hMC];ring
    have M : (2*m-2)*C < 2*m*C :=
      Nat.mul_lt_mul_of_pos_right (by omega) hC
    nlinarith only [J,K,L,M]
  have hmC : m < 2*C := by
    have H := Nat.mul_le_mul_left m (show 1 ≤ B by omega)
    rw [Nat.mul_one] at H
    omega
  have hX : x < (2*C)^2 := hhi.trans_lt (Nat.pow_lt_pow_left hmC (by decide : 2 ≠ 0))
  refine ⟨m,D,A,B,C,hm,hD,hA,hB,hcop,rfl,hXA.symm,hMC,?_,hcap',hlt,hX,?_⟩
  · rw [hG,hBB]
  · intro p hp hP
    rcases hP with hP|hP|hP
    · exact dvd_mul_of_dvd_left (hP.trans (by rw [←hXA];exact dvd_mul_left _ _)) _
    · have hpb : p∣b := hP.trans (by rw [←hBB];exact dvd_mul_left _ _)
      exact dvd_mul_of_dvd_right (by rw [hG];exact dvd_mul_of_dvd_right hpb _) _
    · have hpm2 : p∣m^2 := hP.trans (by rw [hMC];exact dvd_mul_left _ _)
      have hpm : p∣m := hp.dvd_of_dvd_pow hpm2
      exact dvd_mul_of_dvd_right (by rw [hG];exact dvd_mul_of_dvd_left hpm _) _

/-- Converse: each primitive triple has an exact finite list of
ceiling-root lifts. A root must satisfy m²=D*C and the shell
inequality, and the input is exactly D*A. -/
theorem primitive_lift204 {m D A B C : ℕ} (hm : 0 < m) (hD : 0 < D)
    (hA : 0 < A) (hB : 0 < B) (hABC : A+B=C)
    (hSq : m^2=D*C) (hcap : D*B ≤ 2*m-2) :
    g (D*A)=m*(D*B) ∧ m*B < 2*C := by
  have hX : D*A+D*B=m^2 := by rw [←Nat.mul_add,hABC,←hSq]
  have hE : D*A=m^2-D*B := by omega
  have hG : g (D*A)=m*(D*B) := by
    rw [hE]
    exact inverse_product200 m (D*B) (by positivity) hcap
  have hC : 0 < C := by omega
  refine ⟨hG,?_⟩
  by_contra! H
  have J := Nat.mul_le_mul_right m H
  have K := Nat.mul_le_mul_right C hcap
  have L : (D*B)*C=m^2*B := by rw [hSq];ring
  have M : (2*m-2)*C < 2*m*C := Nat.mul_lt_mul_of_pos_right (by omega) hC
  nlinarith only [J,K,L,M]

/-- Abstract form of the classical S-unit finiteness input: an upper
bound H for the heights of primitive additive triples over a specified
prime set. The Deep theorem is not assumed as a Lean axiom; this lemma
makes its precise input explicit. Every nonterminal step supported
on that set then has x < (2H)². -/
theorem smooth_pair_bound204 (S : Finset ℕ) (H x : ℕ)
    (hheight : ∀ A B C : ℕ, 0 < A → 0 < B → A.Coprime B →
      A+B=C → (∀ p : ℕ, p.Prime → (p∣A ∨ p∣B ∨ p∣C) → p∈S) → C ≤ H)
    (hx : 0 < x) (hg : 0 < g x)
    (hS : ∀ p : ℕ, p.Prime → p∣x*g x → p∈S) :
    x < (2*H)^2 := by
  obtain ⟨m,D,A,B,C,hm,hD,hA,hB,hcop,hABC,hX,hM,hG,hcap,hlt,hbound,hprime⟩ :=
    primitive_step204 x hx hg
  have hCH := hheight A B C hA hB hcop hABC (fun p hp hP => hS p hp (hprime p hp hP))
  exact hbound.trans_le (Nat.pow_le_pow_left (by omega) 2)

private theorem three_mod_eight204 (k : ℕ) :
    3^k % 8 = if k%2=0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases h : k%2=0
    · simp [h,show (k+1)%2≠0 by omega]
    · simp [h,show (k+1)%2=0 by omega]

/-- Elementary special case of the normalized S-unit equation:
two positive consecutive powers of 2 and 3 cannot have the larger
value exceed nine. No external Diophantine theorem is used. -/
theorem consecutive_two_three204 (i j : ℕ) :
    (2^i+1=3^j ∨ 3^j+1=2^i) → max (2^i) (3^j) ≤ 9 := by
  intro h
  by_cases hi : i < 3
  · have H : 2^i ≤ 4 := by interval_cases i <;> decide
    omega
  · have h8 : 8∣2^i := by
      simpa using Nat.pow_dvd_pow 2 (show 3 ≤ i by omega)
    have hmod := Nat.mod_eq_zero_of_dvd h8
    rcases h with E|E
    · have h3mod : 3^j % 8 = 1 := by omega
      rw [three_mod_eight204] at h3mod
      have hj : j%2=0 := by split at h3mod <;> omega
      let k := j/2
      have hjk : j=2*k := by dsimp [k];omega
      have hS : (3^k)^2=2^i+1 := by
        rw [E, hjk,Nat.mul_comm 2 k,pow_mul]
      have hL : 3 ≤ 3^k := by
        have hK : 0 < k := by
          by_contra! hK
          have Ez : k=0 := by omega
          simp [Ez] at hS
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ k by omega)
      have hfac : (3^k-1)*(3^k+1)=2^i := by
        zify [show 1 ≤ 3^k by omega]
        nlinarith only [hS]
      have hNear : 3^k=3 := by
        by_contra hNe
        have hBig : 3 < 3^k := by omega
        obtain ⟨a,ha,haE⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show 3^k-1 ∣ 2^i by rw [←hfac];exact dvd_mul_right _ _)
        obtain ⟨b,hb,hbE⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show 3^k+1 ∣ 2^i by rw [←hfac];exact dvd_mul_left _ _)
        have ha2 : 2 ≤ a := by
          by_contra! H
          have hP : 2^a ≤ 2 := by interval_cases a <;> decide
          omega
        have hb2 : 2 ≤ b := by
          by_contra! H
          have hP : 2^b ≤ 2 := by interval_cases b <;> decide
          omega
        have h4a : 4∣3^k-1 := by rw [haE];simpa using Nat.pow_dvd_pow 2 ha2
        have h4b : 4∣3^k+1 := by rw [hbE];simpa using Nat.pow_dvd_pow 2 hb2
        omega
      have h3nine : 3^j=9 := by
        rw [hjk,Nat.mul_comm 2 k,pow_mul,hNear]
        decide
      omega
    · have h3mod := three_mod_eight204 j
      split at h3mod <;> omega

private theorem smooth_two_three_primitive204 (A B C : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C)
    (hS : ∀ p : ℕ, p.Prime → (p∣A ∨ p∣B ∨ p∣C) → p=2 ∨ p=3) :
    C ≤ 9 := by
  have hAC : A.Coprime C := by
    rw [←hABC,add_comm]
    exact Nat.coprime_add_self_right.mpr hcop
  have hBC : B.Coprime C := by
    rw [←hABC]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have hOne : A=1 ∨ B=1 := by
    by_contra! H
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd H.1
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd H.2
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show C≠1 by omega)
    have hPQ : p≠q := by
      intro h;subst q
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hqd) hcop
    have hPR : p≠r := by
      intro h;subst r
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hrd) hAC
    have hQR : q≠r := by
      intro h;subst r
      exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqd hrd) hBC
    have P := hS p hp (Or.inl hpd)
    have Q := hS q hq (Or.inr (Or.inl hqd))
    have R := hS r hr (Or.inr (Or.inr hrd))
    omega
  have hPair : ∀ X : ℕ, 0 < X → X+1=C → X.Coprime C →
      (∀ p : ℕ, p.Prime → p∣X → p=2∨p=3) → C≤9 := by
    intro X hX hXC hco hSX
    by_cases hX1 : X=1
    · omega
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hX1
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show C≠1 by omega)
    have P := hSX p hp hpd
    have Q := hS q hq (Or.inr (Or.inr hqd))
    have hPQ : p≠q := by
      intro h;subst q
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hqd) hco
    have hPowX : X=p^X.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      have D := hSX d hd hdd
      by_contra hNe
      have hdq : d=q := by omega
      subst d
      exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hdd hqd) hco
    have hPowC : C=q^C.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      have D := hS d hd (Or.inr (Or.inr hdd))
      by_contra hNe
      have hdp : d=p := by omega
      subst d
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hdd) hco
    rw [hPowX,hPowC] at hXC
    rcases P with rfl|rfl
    · have E : q=3 := by omega
      subst q
      have H := consecutive_two_three204 X.primeFactorsList.length C.primeFactorsList.length (Or.inl hXC)
      omega
    · have E : q=2 := by omega
      subst q
      have H := consecutive_two_three204 C.primeFactorsList.length X.primeFactorsList.length (Or.inr hXC)
      omega
  rcases hOne with h|h
  · exact hPair B hB (by omega) hBC (fun p hp hd => hS p hp (Or.inr (Or.inl hd)))
  · exact hPair A hA (by omega) hAC (fun p hp hd => hS p hp (Or.inl hd))

/-- Completely elementary Lean-checked special case: all positive
adjacent pairs supported on 2 and 3 fit below 324. -/
theorem smooth_two_three_bound204 (x : ℕ) (hx : 0 < x) (hg : 0 < g x)
    (hS : ∀ p : ℕ, p.Prime → p∣x*g x → p=2 ∨ p=3) : x < 324 := by
  have h := smooth_pair_bound204 {2,3} 9 x
    (by
      intro A B C hA hB hcop hABC hS'
      exact smooth_two_three_primitive204 A B C hA hB hcop hABC
        (fun p hp hd => by simpa using hS' p hp hd))
    hx hg (fun p hp hd => by simpa using hS p hp hd)
  exact h

/-- For odd exponents, the quotients by the two neighboring even
numbers are themselves odd. This is obtained without division or
an appeal to a general Catalan/Pillai theorem. -/
private theorem odd_exp_quotients208 (a k : ℕ) :
    ∃ u v : ℕ, Odd u ∧ Odd v ∧
      (2*a+1)^(2*k+1) = (2*a)*u+1 ∧
      (2*a+1)^(2*k+1)+1 = (2*a+2)*v := by
  induction k with
  | zero =>
    exact ⟨1,1,by decide,by decide,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,hu,hv,hU,hV⟩ := ih
    let P := (2*a+1)^(2*k+1)
    let u' := u+2*((a+1)*P)
    let v' := v+2*(a*P)
    have hP : (2*a+1)^(2*(k+1)+1) = P*(2*a+1)^2 := by
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    have hu' : Odd u' := by
      obtain ⟨j,hj⟩:=hu
      exact ⟨j+(a+1)*P,by dsimp [u'];omega⟩
    have hv' : Odd v' := by
      obtain ⟨j,hj⟩:=hv
      exact ⟨j+a*P,by dsimp [v'];omega⟩
    have hU' : P*(2*a+1)^2=(2*a)*u'+1 := by
      change P=(2*a)*u+1 at hU
      dsimp only [u']
      linear_combination hU
    have hV' : P*(2*a+1)^2+1=(2*a+2)*v' := by
      change P+1=(2*a+2)*v at hV
      dsimp only [v']
      linear_combination hV
    exact ⟨u',v',hu',hv',by rw [hP,hU'],by rw [hP,hV']⟩

private theorem odd_dvd_two_pow208 (v i : ℕ) (hv : Odd v) (hd : v ∣ 2^i) : v=1 := by
  obtain ⟨j,hj,hE⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  by_cases h : j=0
  · simp [h] at hE
    exact hE
  · have h2 : 2∣v := by
      rw [hE]
      simpa using Nat.pow_dvd_pow 2 (show 1 ≤ j by omega)
    obtain ⟨k,hk⟩ := hv
    obtain ⟨l,hl⟩ := h2
    omega

/-- All neighboring powers of 2 and a fixed odd base p>=3 arise from
p itself, except the universal pair 8,9 when p=3 (and exponents
zero). In particular no pair with two larger nontrivial exponents
appears. -/
private theorem consecutive_two_odd208 (p i j : ℕ) (hp : 3 ≤ p) (ho : Odd p)
    (h : 2^i+1=p^j ∨ p^j+1=2^i) :
    max (2^i) (p^j)=2 ∨
    (2^i+1=p ∧ max (2^i) (p^j)=p) ∨
    (p+1=2^i ∧ max (2^i) (p^j)=p+1) ∨
    (p=3 ∧ max (2^i) (p^j)=9) := by
  by_cases hjz : j=0
  · simp [hjz] at h ⊢
    omega
  by_cases hj : j%2=1
  · obtain ⟨a,ha⟩:=ho
    let k:=j/2
    have hjk : j=2*k+1 := by dsimp [k];omega
    obtain ⟨u,v,hu,hv,hU,hV⟩:=odd_exp_quotients208 a k
    rw [←ha,←hjk] at hU hV
    have hpa : 2*a+1=p:=ha.symm
    rcases h with E|E
    · have hF : 2^i=(2*a)*u := by omega
      have hdu : u∣2^i := by rw [hF];exact dvd_mul_left _ _
      have hOne := odd_dvd_two_pow208 u i hu hdu
      rw [hOne,Nat.mul_one] at hF
      have hEq : 2^i+1=p := by omega
      exact Or.inr (Or.inl ⟨hEq,by omega⟩)
    · have hF : 2^i=(2*a+2)*v := by omega
      have hdv : v∣2^i := by rw [hF];exact dvd_mul_left _ _
      have hOne := odd_dvd_two_pow208 v i hv hdv
      rw [hOne,Nat.mul_one] at hF
      have hEq : p+1=2^i := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hEq,by omega⟩))
  · let k:=j/2
    have hjk : j=2*k := by dsimp [k];omega
    have hk : 1 ≤ k := by dsimp [k];omega
    have hS : p^j=(p^k)^2 := by rw [hjk,Nat.mul_comm 2 k,pow_mul]
    have hL : p ≤ p^k := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < p) hk
    have hPk : 3 ≤ p^k := hp.trans hL
    have hOddK : Odd (p^k) := ho.pow
    rcases h with E|E
    · have hfac : (p^k-1)*(p^k+1)=2^i := by
        zify [show 1 ≤ p^k by omega]
        nlinarith only[hS,E]
      have hNear : p^k=3 := by
        by_contra hNe
        have hBig : 3 < p^k := by omega
        obtain ⟨a,ha,haE⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show p^k-1 ∣ 2^i by rw [←hfac];exact dvd_mul_right _ _)
        obtain ⟨b,hb,hbE⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show p^k+1 ∣ 2^i by rw [←hfac];exact dvd_mul_left _ _)
        have ha2 : 2 ≤ a := by
          by_contra! H
          have hP : 2^a ≤ 2 := by interval_cases a <;> decide
          omega
        have hb2 : 2 ≤ b := by
          by_contra! H
          have hP : 2^b ≤ 2 := by interval_cases b <;> decide
          omega
        have h4a : 4∣p^k-1 := by rw [haE];simpa using Nat.pow_dvd_pow 2 ha2
        have h4b : 4∣p^k+1 := by rw [hbE];simpa using Nat.pow_dvd_pow 2 hb2
        omega
      have hNine : p^j=9 := by rw [hS,hNear];decide
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
    · obtain ⟨a,ha⟩:=hOddK
      have hMod : (p^k)^2=4*(a*a+a)+1 := by rw [ha];ring
      have hLarge : 4 ≤ 2^i := by nlinarith only [hS,E,hPk]
      have hi : 2 ≤ i := by
        by_contra! H
        have J : 2^i ≤ 2 := by interval_cases i <;> decide
        omega
      have h4 : 4∣2^i := by simpa using Nat.pow_dvd_pow 2 hi
      obtain ⟨b,hb⟩ := h4
      omega

/-- Primitive positive triples using at most 2 and a fixed odd prime
p are exactly restricted to height 2, the neighboring powers
p and p+1 if one of p-1 or p+1 is a power of 2, or 9 when p=3. -/
private theorem two_prime_height208 (p A B C : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) (hABC : A+B=C)
    (hS : ∀ q : ℕ, q.Prime → (q∣A ∨ q∣B ∨ q∣C) → q=2 ∨ q=p) :
    (A=1 ∨ B=1) ∧ (C=2 ∨ (∃ i : ℕ, 2^i+1=p ∧ C=p) ∨
      (∃ i : ℕ, p+1=2^i ∧ C=p+1) ∨ (p=3 ∧ C=9)) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hAC : A.Coprime C := by
    rw [←hABC,add_comm]
    exact Nat.coprime_add_self_right.mpr hcop
  have hBC : B.Coprime C := by
    rw [←hABC]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have hOne : A=1 ∨ B=1 := by
    by_contra! H
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd H.1
    obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd H.2
    obtain ⟨t,ht,htd⟩ := Nat.exists_prime_and_dvd (show C≠1 by omega)
    have hRS : r≠s := by
      intro h;subst s
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt hrd hsd) hcop
    have hRT : r≠t := by
      intro h;subst t
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt hrd htd) hAC
    have hST : s≠t := by
      intro h;subst t
      exact (Nat.not_coprime_of_dvd_of_dvd hs.one_lt hsd htd) hBC
    have R := hS r hr (Or.inl hrd)
    have S := hS s hs (Or.inr (Or.inl hsd))
    have T := hS t ht (Or.inr (Or.inr htd))
    omega
  have hPair : ∀ X : ℕ, 0 < X → X+1=C → X.Coprime C →
      (∀ q : ℕ, q.Prime → q∣X → q=2∨q=p) →
      C=2 ∨ (∃ i : ℕ, 2^i+1=p ∧ C=p) ∨
        (∃ i : ℕ, p+1=2^i ∧ C=p+1) ∨ (p=3 ∧ C=9) := by
    intro X hX hXC hco hSX
    by_cases hX1 : X=1
    · exact Or.inl (by omega)
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hX1
    obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd (show C≠1 by omega)
    have R := hSX r hr hrd
    have S := hS s hs (Or.inr (Or.inr hsd))
    have hRS : r≠s := by
      intro h;subst s
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt hrd hsd) hco
    have hPowX : X=r^X.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      have D := hSX d hd hdd
      by_contra hNe
      have hds : d=s := by omega
      subst d
      exact (Nat.not_coprime_of_dvd_of_dvd hs.one_lt hdd hsd) hco
    have hPowC : C=s^C.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      have D := hS d hd (Or.inr (Or.inr hdd))
      by_contra hNe
      have hdr : d=r := by omega
      subst d
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt hrd hdd) hco
    rw [hPowX,hPowC] at hXC
    have fromMax (i j : ℕ) (hM : max (2^i) (p^j)=C)
        (hAdj : 2^i+1=p^j ∨ p^j+1=2^i) :
        C=2 ∨ (∃ i : ℕ, 2^i+1=p ∧ C=p) ∨
          (∃ i : ℕ, p+1=2^i ∧ C=p+1) ∨ (p=3 ∧ C=9) := by
      rcases consecutive_two_odd208 p i j hp3 hOdd hAdj with H|H|H|H
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨i,H.1,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i,H.1,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨H.1,by omega⟩))
    rcases R with rfl|rfl
    · have E : s=p := by omega
      subst s
      exact fromMax X.primeFactorsList.length C.primeFactorsList.length (by omega) (Or.inl hXC)
    · have E : s=2 := by omega
      subst s
      exact fromMax C.primeFactorsList.length X.primeFactorsList.length (by omega) (Or.inr hXC)
  refine ⟨hOne,?_⟩
  rcases hOne with h|h
  · exact hPair B hB (by omega) hBC (fun q hq hd => hS q hq (Or.inr (Or.inl hd)))
  · exact hPair A hA (by omega) hAC (fun q hq hd => hS q hq (Or.inl hd))

/-- Uniform local bound, and complete restriction for any fixed two
primes {2,p}: if p is not adjacent to a power of two, only the step
2 -> 4 is supported on that set. Also x < (2*max(9,p+1))². -/
theorem two_prime_pair208 (x p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hx : 0 < x) (hg : 0 < g x)
    (hS : ∀ q : ℕ, q.Prime → q∣x*g x → q=2∨q=p) :
    x < (2*max 9 (p+1))^2 ∧
    (x=2 ∨ (∃ i : ℕ, 2^i+1=p ∨ p+1=2^i)) := by
  obtain ⟨m,D,A,B,C,hm,hD,hA,hB,hcop,hABC,hX,hM,hG,hcap,hlt,hbound,hprime⟩ :=
    primitive_step204 x hx hg
  obtain ⟨hOne,H⟩ := two_prime_height208 p A B C hp hp3 hA hB hcop hABC
    (fun q hq hQ=>hS q hq (hprime q hq hQ))
  have hCH : C ≤ max 9 (p+1) := by
    rcases H with H|⟨i,hi,H⟩|⟨i,hi,H⟩|⟨hp',H⟩ <;> omega
  refine ⟨hbound.trans_le (Nat.pow_le_pow_left (by omega) 2),?_⟩
  rcases H with H|⟨i,hi,H⟩|⟨i,hi,H⟩|⟨hp',H⟩
  · have hA1 : A=1 := by omega
    have hB1 : B=1 := by omega
    simp [hA1] at hX
    rw [H] at hM
    simp [hB1,H] at hlt
    have hm3 : m ≤ 3 := by omega
    have hm2 : 2 ≤ m := by
      by_contra! h
      have Hm : m=1 := by omega
      rw [Hm] at hM
      norm_num at hM
      omega
    interval_cases m <;> norm_num at hM <;> omega
  · exact Or.inr ⟨i,Or.inl hi⟩
  · exact Or.inr ⟨i,Or.inr hi⟩
  · exact Or.inr ⟨1,Or.inl (by norm_num;omega)⟩

/-- On a nonterminal large step supported by {2,p}, p must be a
Mersenne prime. The input is divisible by p and the output is a power
of two, so another such step cannot immediately follow it. -/
theorem sparse_nonterminal208 (x p : ℕ)
    (hp : p.Prime) (hp3 : 3 < p) (hx : 324 < x) (hg : 0 < g x) (hgg : 0 < g (g x))
    (hS : ∀ q : ℕ, q.Prime → q∣x*g x → q=2∨q=p) :
    ∃ i j k : ℕ, p+1=2^i ∧ x=p*2^j ∧ g x=2^k ∧ x < (2*(p+1))^2 := by
  obtain ⟨m,D,A,B,C,hm,hD,hA,hB,hcop,hABC,hX,hM,hG,hcap,hlt,hbound,hprime⟩ :=
    primitive_step204 x (by omega) hg
  obtain ⟨hOne,H⟩:=two_prime_height208 p A B C hp (by omega) hA hB hcop hABC
    (fun q hq hQ=>hS q hq (hprime q hq hQ))
  rcases H with H|⟨i,hi,H⟩|⟨i,hi,H⟩|⟨hp',H⟩
  · rw [H] at hbound
    norm_num at hbound
    omega
  · have hpm2 : p∣m^2 := by rw [hM,H];exact dvd_mul_left _ _
    have hpm := hp.dvd_of_dvd_pow hpm2
    obtain ⟨k,hk⟩:=hpm
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun E => by rw [hk,E,Nat.mul_zero] at hm;omega)
    have hKB : k*B < 2 := by
      rw [H,hk] at hlt
      rw [Nat.mul_assoc] at hlt
      exact Nat.lt_of_mul_lt_mul_left (by simpa only [Nat.mul_comm 2 p] using hlt)
    have hK : k=1 := by nlinarith only[hKB,hk0,hB,Nat.mul_le_mul_left k (show 1 ≤ B by omega)]
    have hB1 : B=1 := by simp [hK] at hKB;omega
    have hmP : m=p := by simpa [hK] using hk
    have hDP : D=p := by
      rw [H,hmP] at hM
      have E : p*p=D*p := by simpa [pow_two] using hM
      exact Nat.eq_of_mul_eq_mul_right hp.pos E.symm
    rw [hmP,hDP,hB1,Nat.mul_one,←pow_two] at hG
    rw [hG,g_sq] at hgg
    omega
  · have hi3 : 3 ≤ i := by
      by_contra! hi3
      have h : 2^i ≤ 4 := by interval_cases i <;> decide
      omega
    have hC8 : 8∣C := by
      rw [H,hi]
      simpa using Nat.pow_dvd_pow 2 hi3
    have h8 : 8∣m^2 := hC8.trans (by rw [hM];exact dvd_mul_left _ _)
    have hmBig : 3 ≤ m := by
      by_contra! Hm
      have J : m^2 ≤ 4 := Nat.pow_le_pow_left (by omega : m ≤ 2) 2
      have K : C ≤ D*C := by simpa using Nat.mul_le_mul_right C (show 1 ≤ D by omega)
      omega
    have hB1 : B=1 := by
      rcases hOne with hA1|hB1
      · have hbP : B=p := by omega
        have K := Nat.mul_le_mul_right p hmBig
        rw [H,hbP] at hlt
        omega
      · exact hB1
    have hAP : A=p := by omega
    have h2 : 2∣m := (by decide : Nat.Prime 2).dvd_of_dvd_pow ((show 2∣8 by decide).trans h8)
    have hnpm : ¬p∣m := by
      intro hpm
      have hcop : Nat.Coprime 2 p := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr
        (fun hd => by
          have E := hp.eq_two_or_odd'
          rcases E with E|E
          · omega
          · obtain ⟨a,ha⟩:=E
            obtain ⟨b,hb⟩:=hd
            omega)
      have hd : 2*p∣m := hcop.mul_dvd_of_dvd_of_dvd h2 hpm
      obtain ⟨k,hk⟩:=hd
      rw [H,hB1,Nat.mul_one,hk] at hlt
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun E => by rw [hk,E,Nat.mul_zero] at hm;omega)
      have hk1 : k=1 := by
        by_contra! hk1
        have J := Nat.mul_le_mul_left (2*p) (show 2 ≤ k by omega)
        omega
      have hEq : m=2*p := by simpa [hk1] using hk
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      have hmod : m^2=8*(2*a*a+2*a)+4 := by rw [hEq,ha];ring
      obtain ⟨b,hb⟩:=h8
      omega
    have hpM : ∀ q : ℕ, q.Prime → q∣m → q=2 := by
      intro q hq hqm
      have hqG : q∣g x := by rw [hG];exact dvd_mul_of_dvd_left hqm _
      rcases hS q hq (dvd_mul_of_dvd_right hqG _) with Eq|Eq
      · exact Eq
      · subst q;exact (hnpm hqm).elim
    have hmPow : m=2^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hq hd=>hpM _ hq hd)
    have hDD : D∣m^2 := by rw [hM];exact dvd_mul_right _ _
    rw [hmPow,←pow_mul] at hDD
    obtain ⟨j,hj,hDj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hDD
    refine ⟨i,j,m.primeFactorsList.length+j,hi,?_,?_,by rwa [H] at hbound⟩
    · rw [hX,hAP,hDj,Nat.mul_comm]
    · calc
        g x=m*D := by rw [hG,hB1,Nat.mul_one]
        _=2^m.primeFactorsList.length*2^j := congrArg₂ (·*·) hmPow hDj
        _=2^(m.primeFactorsList.length+j) := by rw [pow_add]
  · omega

/-- An injective orbit leaves every finite initial interval for good.
This is stronger than merely having arbitrarily large individual terms. -/
theorem injective_eventually_above204 {n : ℕ}
    (hinj : Function.Injective (fun t : ℕ => g^[t] n)) (K : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, K < g^[t] n := by
  let F : ℕ → ℕ := fun t => g^[t] n
  have hfin : (F ⁻¹' Set.Iic K).Finite :=
    (Set.finite_Iic K).preimage hinj.injOn
  obtain ⟨M,hM⟩ := hfin.bddAbove
  refine ⟨M+1,fun t ht => ?_⟩
  by_contra! H
  have hmem : t ∈ F ⁻¹' Set.Iic K := H
  have J := hM hmem
  omega

/-- Assuming the explicit classical finite-height input (which follows
from the S-unit theorem), every sufficiently late adjacent pair
in an injective orbit has a prime outside S. The argument is local,
not a claim that the original boundedness conjecture is solved. -/
theorem escape_smooth204 {n : ℕ} (hinj : Function.Injective (fun t : ℕ => g^[t] n))
    (S : Finset ℕ) (H : ℕ)
    (hheight : ∀ A B C : ℕ, 0 < A → 0 < B → A.Coprime B →
      A+B=C → (∀ p : ℕ, p.Prime → (p∣A ∨ p∣B ∨ p∣C) → p∈S) → C ≤ H) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ p : ℕ, p.Prime ∧ p∉S ∧ p∣(g^[t] n)*(g^[t+1] n) := by
  obtain ⟨T,hT⟩ := injective_eventually_above204 hinj ((2*H)^2)
  refine ⟨T,fun t ht => ?_⟩
  have h1 := hT t ht
  have h2 := hT (t+1) (by omega)
  rw [Function.iterate_succ_apply'] at h2
  by_contra! hNo
  have hS : ∀ p : ℕ, p.Prime → p∣(g^[t] n)*g (g^[t] n) → p∈S := by
    intro p hp hd
    by_contra! h
    exact hNo p hp h (by rwa [Function.iterate_succ_apply'])
  have H' := smooth_pair_bound204 S H (g^[t] n) hheight (by omega) (by omega) hS
  omega

/-- Unconditional cofinite escape from prime support {2,3}. -/
theorem escape_two_three204 {n : ℕ} (hinj : Function.Injective (fun t : ℕ => g^[t] n)) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p∣(g^[t] n)*(g^[t+1] n) := by
  obtain ⟨T,hT⟩ := escape_smooth204 hinj {2,3} 9 (by
    intro A B C hA hB hcop hABC hS
    exact smooth_two_three_primitive204 A B C hA hB hcop hABC
      (fun p hp hd => by simpa using hS p hp hd))
  refine ⟨T,fun t ht => ?_⟩
  obtain ⟨p,hp,hout,hpd⟩ := hT t ht
  have E : p≠2 ∧ p≠3 := by simpa using hout
  exact ⟨p,hp,by have := hp.two_le;omega,hpd⟩

/-- A dense adjacent pair involves at least two distinct odd primes. -/
private def DensePair208 (x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p≠q ∧ p∣x*g x ∧ q∣x*g x

/-- The only possible large sparse nonterminal pair has a Mersenne
prime in its input, and a pure power of two as its output. -/
private def SparsePair208 (x : ℕ) : Prop :=
  ∃ p i j k : ℕ, p.Prime ∧ 3 < p ∧ p+1=2^i ∧ x=p*2^j ∧ g x=2^k ∧ x < (2*(p+1))^2

private theorem large_pair208 (x : ℕ) (hx : 324 < x) (hg : 0 < g x) (hgg : 0 < g (g x)) :
    DensePair208 x ∨ SparsePair208 x := by
  by_cases hDense : DensePair208 x
  · exact Or.inl hDense
  · have hP : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p∣x*g x := by
      by_contra! H
      have hS : ∀ q : ℕ, q.Prime → q∣x*g x → q=2∨q=3 := by
        intro q hq hqd
        have hq2 := hq.two_le
        by_contra! h
        exact H q hq (by omega) hqd
      have J := smooth_two_three_bound204 x (by omega) hg hS
      omega
    obtain ⟨p,hp,hp3,hpd⟩ := hP
    have hS : ∀ q : ℕ, q.Prime → q∣x*g x → q=2∨q=p := by
      intro q hq hqd
      by_contra! h
      have hq2 := hq.two_le
      exact hDense ⟨p,q,hp,hq,by omega,by omega,by omega,hpd,hqd⟩
    obtain ⟨i,j,k,hi,hx',hg',hbound⟩ := sparse_nonterminal208 x p hp hp3 hx hg hgg hS
    exact Or.inr ⟨p,i,j,k,hp,hp3,hi,hx',hg',hbound⟩

private theorem sparse_not_follow208 {x : ℕ} (h : SparsePair208 x) :
    ¬SparsePair208 (g x) := by
  intro H
  obtain ⟨p,i,j,k,hp,hp3,hi,hX,hG,hbound⟩ := h
  obtain ⟨q,a,b,c,hq,hq3,ha,hX',hG',hbound'⟩ := H
  have hd : q∣2^k := by rw [←hG,hX'];exact dvd_mul_right _ _
  have h2 := hq.dvd_of_dvd_pow hd
  have J := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

/-- In a hypothetical unbounded trajectory, eventually every
adjacent pair is dense or has the exact Mersenne form. Two sparse
pairs can never be consecutive. Consequently at least one of any
two consecutive adjacent pairs contains two distinct odd primes. -/
private def ArithmeticEscape208 (n : ℕ) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    (DensePair208 (g^[t] n) ∨ SparsePair208 (g^[t] n)) ∧
    (DensePair208 (g^[t] n) ∨ DensePair208 (g^[t+1] n))

theorem arithmetic_escape208 {n : ℕ}
    (hinj : Function.Injective (fun t:ℕ=>g^[t] n)) : ArithmeticEscape208 n := by
  obtain ⟨T,hT⟩:=injective_eventually_above204 hinj 324
  refine ⟨T,fun t ht=>?_⟩
  let x := g^[t] n
  have h0 : 324 < x := hT t ht
  have h1 := hT (t+1) (by omega)
  rw [Function.iterate_succ_apply'] at h1
  change 324 < g x at h1
  have h2 := hT (t+2) (by omega)
  rw [show t+2=(t+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply'] at h2
  change 324 < g (g x) at h2
  have h3 := hT (t+3) (by omega)
  rw [show t+3=((t+1)+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at h3
  change 324 < g (g (g x)) at h3
  have H := large_pair208 x h0 (by omega) (by omega)
  refine ⟨H,?_⟩
  rcases H with hd|hs
  · exact Or.inl hd
  · have H' := large_pair208 (g x) h1 (by omega) (by omega)
    rw [Function.iterate_succ_apply']
    exact Or.inr (H'.resolve_right (sparse_not_follow208 hs))


private def SmoothEscape204 (n : ℕ) : Prop :=
  ArithmeticEscape208 n ∧
  (∃ T : ℕ, ∀ t ≥ T, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p∣(g^[t] n)*(g^[t+1] n)) ∧
  (∀ S : Finset ℕ, ∀ H : ℕ,
    (∀ A B C : ℕ, 0 < A → 0 < B → A.Coprime B → A+B=C →
      (∀ p : ℕ, p.Prime → (p∣A ∨ p∣B ∨ p∣C) → p∈S) → C≤H) →
    ∃ T : ℕ, ∀ t ≥ T, ∃ p : ℕ, p.Prime ∧ p∉S ∧ p∣(g^[t] n)*(g^[t+1] n))

theorem smooth_escape_family204 {n : ℕ}
    (hinj : Function.Injective (fun t : ℕ => g^[t] n)) : SmoothEscape204 n :=
  ⟨arithmetic_escape208 hinj,escape_two_three204 hinj,escape_smooth204 hinj⟩

/-- The normalized height along any injective trajectory tends to
infinity; the local normalized triple itself is not asserted to
follow a deterministic recurrence. -/
private def HeightEscape204 (n : ℕ) : Prop :=
  ∀ H : ℕ, ∃ T : ℕ, ∀ t ≥ T, ∀ C : ℕ,
    g^[t] n < (2*C)^2 → H < C

theorem height_escape204 {n : ℕ}
    (hinj : Function.Injective (fun t : ℕ => g^[t] n)) : HeightEscape204 n := by
  intro H
  obtain ⟨T,hT⟩ := injective_eventually_above204 hinj ((2*H)^2)
  refine ⟨T,fun t ht C hC => ?_⟩
  by_contra! H'
  have J : (2*C)^2 ≤ (2*H)^2 := Nat.pow_le_pow_left (by omega) 2
  exact (not_lt_of_ge (le_of_lt (hC.trans_le J))) (hT t ht)

/-- Uniform sharp multiplicative growth bound. The quadratic
difference from the lower shell is 2(m-3)(m-4), nonnegative for
integer m. Equality occurs at x=5 and x=10. -/
theorem growth_cap210 (x : ℕ) : 5*g x ≤ 12*x := by
  by_cases hx : x=0
  · simp [hx,g_zero]
  · let m:=csqrt x
    let b:=m^2-x
    have hhi : x ≤ m^2 := (csqrt_bounds x).1
    have hlo : (m-1)^2 < x := (csqrt_bounds x).2 (by omega)
    have hm : 0 < m := by
      by_contra! h
      have E : m=0 := by omega
      rw [E] at hhi
      norm_num at hhi
      omega
    have hgap : m^2=(m-1)^2+(2*m-1) := by
      zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
      ring
    have hb : b ≤ 2*m-2 := by dsimp [b];omega
    have hG : g x=m*b := rfl
    have h1 := Nat.mul_le_mul_left m hb
    have h2 : 10*m*(m-1) ≤ 12*((m-1)^2+1) := by
      zify [show 1 ≤ m by omega]
      by_cases h : m ≤ 3
      · nlinarith only[mul_nonneg_of_nonpos_of_nonpos (show (m:ℤ)-3 ≤ 0 by omega) (show (m:ℤ)-4 ≤ 0 by omega)]
      · have h4 : 4 ≤ m := by omega
        nlinarith only[mul_nonneg (show 0 ≤ (m:ℤ)-3 by omega) (show 0 ≤ (m:ℤ)-4 by omega)]
    have h3 : 5*g x ≤ 10*m*(m-1) := by
      rw [hG]
      have hB : 2*m-2=2*(m-1) := by omega
      rw [hB] at h1
      nlinarith only[h1]
    exact h3.trans (h2.trans (Nat.mul_le_mul_left 12 (by omega)))

/-- Every eligible factorization of a positive prime power has
both factors powers of the same prime, with root exponent at least
the deficit exponent. -/
private theorem prime_power_factor210 (p k a b : ℕ) (hp : p.Prime)
    (hb : 0 < b) (hcap : b ≤ 2*a-2) (hEq : p^k=a*b) :
    ∃ i j : ℕ, a=p^i ∧ b=p^j ∧ i+j=k ∧ j ≤ i := by
  have haD : a∣p^k := by rw [hEq];exact dvd_mul_right _ _
  have hbD : b∣p^k := by rw [hEq];exact dvd_mul_left _ _
  obtain ⟨i,hi,hA⟩ := (Nat.dvd_prime_pow hp).mp haD
  obtain ⟨j,hj,hB⟩ := (Nat.dvd_prime_pow hp).mp hbD
  have hK : i+j=k := by
    have H : p^k=p^(i+j) := by rw [hEq,hA,hB,pow_add]
    exact (Nat.pow_right_injective hp.two_le H).symm
  have hji : j ≤ i := by
    by_contra! H
    have J : p^(i+1) ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_succ,←hA,←hB] at J
    have h2 := Nat.mul_le_mul_left a hp.two_le
    omega
  exact ⟨i,j,hA,hB,hK,hji⟩

/-- The least predecessor of p^k is explicit for every k>0,
attained at the balanced split ceil(k/2),floor(k/2). -/
theorem prime_power_min_inverse210 (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    let a:=p^((k+1)/2)
    let b:=p^(k/2)
    g (a^2-b)=p^k ∧ ∀ x : ℕ, g x=p^k → a^2-b ≤ x := by
  let i:=(k+1)/2
  let j:=k/2
  let a:=p^i
  let b:=p^j
  change g (a^2-b)=p^k ∧ ∀ x : ℕ, g x=p^k → a^2-b ≤ x
  have hi : 1 ≤ i := by dsimp [i];omega
  have hji : j ≤ i := by dsimp [i,j];omega
  have hs : i+j=k := by dsimp [i,j];omega
  have ha2 : 2 ≤ a := hp.two_le.trans (by dsimp [a];simpa using Nat.pow_le_pow_right hp.pos hi)
  have hb : 0 < b := by dsimp [b];exact pow_pos hp.pos _
  have hab : b ≤ a := by dsimp [a,b];exact Nat.pow_le_pow_right hp.pos hji
  have hcap : b ≤ 2*a-2 := by omega
  have hEq : a*b=p^k := by dsimp [a,b];rw [←pow_add,hs]
  refine ⟨by rw [inverse_product200 a b hb hcap,hEq],?_⟩
  intro x hx
  obtain ⟨c,d,hd,hcd,hX,hxE⟩ := (inverse_iff200 (p^k) x (pow_pos hp.pos _)).mp hx
  obtain ⟨I,J,hCE,hDE,hIJ,hJI⟩:=prime_power_factor210 p k c d hp hd hcd hX
  have hiI : i ≤ I := by dsimp [i];omega
  have hAC : a ≤ c := by
    rw [hCE]
    dsimp [a]
    exact Nat.pow_le_pow_right hp.pos hiI
  have hMul : a*b=c*d := hEq.trans hX
  rcases hAC.eq_or_lt with E|hlt
  · have hbd : b=d := by
      rw [←E] at hMul
      exact Nat.eq_of_mul_eq_mul_left (by omega) hMul
    rw [E,hbd,hxE]
  · rw [hxE]
    exact (inverse_order200 hb hd hcap hcd hMul hlt).le

/-- A positive first image which is a prime power either is a square
and reaches zero on the next step, or is an odd power and is already
strictly below its predecessor. -/
theorem prime_power_return210 {x p k : ℕ} (hx : 0 < x) (hp : p.Prime) (hG : g x=p^k) :
    (g x < x) ∨ (g (g x)=0) := by
  by_cases hk : k%2=0
  · right
    have E : k=(k/2)*2 := by omega
    rw [hG,E,pow_mul,g_sq]
  · left
    obtain ⟨a,b,hb,hcap,hEq,hX⟩ := (inverse_iff200 (p^k) x (pow_pos hp.pos _)).mp hG
    obtain ⟨i,j,ha,hbE,hK,hji⟩:=prime_power_factor210 p k a b hp hb hcap hEq
    have hj : j < i := by omega
    have H : p^(j+1) ≤ p^i := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_succ,←hbE,←ha] at H
    have h2' : 2*b ≤ p*b := Nat.mul_le_mul_right b hp.two_le
    have h2 : 2*b ≤ a := h2'.trans (by simpa [Nat.mul_comm] using H)
    have hA2 : 2 ≤ a := by omega
    have hI := Nat.mul_le_mul_left a h2
    have hB := Nat.mul_le_mul_right b hA2
    have hSum : a*b+b < a^2 := by nlinarith only[hI,hB,hb]
    rw [hG,hEq,hX]
    omega

/-- Any square modulo eight is 0,1 or 4. -/
private theorem square_mod8_210 (s : ℕ) :
    s^2%8=0 ∨ s^2%8=1 ∨ s^2%8=4 := by
  rw [Nat.pow_mod]
  let r:=s%8
  change r^2%8=0 ∨ r^2%8=1 ∨ r^2%8=4
  have H : r<8 := Nat.mod_lt s (by decide : 0<8)
  interval_cases r <;> decide

/-- In a dyadic odd power >=8 the lower square is separated by at
least four. This prohibits a near-maximal second expansion. -/
private theorem dyadic_return210 {x k : ℕ} (hk : 3 ≤ k) (ho : k%2=1)
    (hG : g x=2^k) : g (g x) < x := by
  let y:=2^k
  obtain ⟨a,b,hb,hcap,hEq,hX⟩ := (inverse_iff200 y x (by dsimp [y];positivity)).mp hG
  obtain ⟨i,j,ha,hbE,hK,hji⟩:=prime_power_factor210 2 k a b (by decide) hb hcap hEq
  have hj : j < i := by omega
  have H : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [pow_succ,←hbE,←ha] at H
  have h2 : 2*b ≤ a := by simpa [Nat.mul_comm] using H
  have hY : 2*y ≤ a^2 := by rw [hEq];nlinarith only[Nat.mul_le_mul_left a h2]
  let m:=csqrt y
  have hhi : y ≤ m^2 := (csqrt_bounds y).1
  have hlo : (m-1)^2 < y := (csqrt_bounds y).2 (by dsimp [y];positivity)
  have hm : 0 < m := by
    have hy : 0 < y := by dsimp [y];positivity
    by_contra! h
    have E : m=0 := by omega
    rw [E] at hhi
    norm_num at hhi
    omega
  have hg : g y=m*(m^2-y) := rfl
  have h8 : 8∣y := by dsimp[y];simpa using Nat.pow_dvd_pow 2 hk
  have hMod := Nat.mod_eq_zero_of_dvd h8
  have hGap : (m-1)^2+4 ≤ y := by
    have hS := square_mod8_210 (m-1)
    omega
  have hB : b < m := by
    by_contra! H
    have J := Nat.pow_le_pow_left H 2
    have K := Nat.mul_le_mul_left b h2
    rw [hEq] at hhi
    nlinarith only[J,K,hhi,pow_pos hb 2]
  have hgapEq : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hm3 : 3 ≤ m := by
    have h8y : 8 ≤ y := by dsimp[y];simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    by_contra! H
    have J : m^2 ≤ 4 := Nat.pow_le_pow_left (by omega : m ≤ 2) 2
    omega
  have hCap : m^2-y ≤ 2*m-5 := by omega
  have hZ := Nat.mul_le_mul_left m hCap
  have hB2 : 5 ≤ 2*m := by omega
  have hZg : g y ≤ m*(2*m-5) := by rw [hg];exact hZ
  have E : m*(2*m-5)+5*m=2*m^2 := by zify [hB2];ring
  have hBelow : g y+b < 2*y := by omega
  rw [hG]
  change g y < x
  rw [hX]
  omega

/-- In fact every prime-power image other than 2 has a strictly
smaller second iterate. For odd primes this follows from the sharp
growth cap and the larger factor gap; for odd dyadic powers it is
the modulo-eight obstruction. -/
theorem prime_power_second_return210 {x p k : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hG : g x=p^k) (hNot : p^k≠2) : g (g x) < x := by
  by_cases hk : k%2=0
  · have E : k=(k/2)*2 := by omega
    rw [hG,E,pow_mul,g_sq]
    exact hx
  · by_cases hp2 : p=2
    · subst p
      have hk3 : 3 ≤ k := by
        by_contra! H
        interval_cases k <;> norm_num at *
      exact dyadic_return210 hk3 (by omega) hG
    · obtain ⟨a,b,hb,hcap,hEq,hX⟩ := (inverse_iff200 (p^k) x (pow_pos hp.pos _)).mp hG
      obtain ⟨i,j,ha,hbE,hK,hji⟩:=prime_power_factor210 p k a b hp hb hcap hEq
      have hj : j < i := by omega
      have H : p^(j+1) ≤ p^i := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ,←hbE,←ha] at H
      have hp3 : 3 ≤ p := by have := hp.two_le;omega
      have h3' : 3*b ≤ p*b := Nat.mul_le_mul_right b hp3
      have h3 : 3*b ≤ a := h3'.trans (by simpa [Nat.mul_comm] using H)
      have ha3 : 3 ≤ a := by omega
      have hA := Nat.mul_le_mul_left a h3
      have hB := Nat.mul_le_mul_right b ha3
      have hcapG := growth_cap210 (g x)
      have hSX : x+b=a^2 := by
        have hbb : b≤a^2 := by nlinarith only[h3,hb,ha3]
        omega
      have h3X : 8*(a*b)≤3*x := by nlinarith only[hA,hB,hSX]
      rw [hG,hEq] at hcapG ⊢
      have hPos := Nat.mul_pos (by omega : 0<a) hb
      nlinarith only[hcapG,h3X,hPos]

/-- A least unbounded start cannot have a positive prime-power
first image. This excludes every sparse Mersenne first step as well. -/
private def NoPrimePowerImage210 (n : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → g n≠p^k

private theorem no_prime_power_image210 (n : ℕ) (hn : 0 < n)
    (hAbove : OrbitAbove200 n) : NoPrimePowerImage210 n := by
  intro p k hp h
  rcases prime_power_return210 hn hp h with hDesc|hZero
  · have J := hAbove 1 (by decide)
    simp at J
    omega
  · have J := hAbove 2 (by decide)
    have E : g^[2] n=0 := by simpa [Function.iterate_succ_apply'] using hZero
    omega

/-- Every sufficiently late sparse Mersenne pair in an injective orbit
is strictly descending both in one step and in two steps. -/
private def SparseDescent210 (n : ℕ) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, SparsePair208 (g^[t] n) →
    g^[t+1] n < g^[t] n ∧ g^[t+2] n < g^[t] n

private theorem sparse_descent210 {n : ℕ}
    (hinj : Function.Injective (fun t:ℕ=>g^[t] n)) : SparseDescent210 n := by
  obtain ⟨T,hT⟩:=injective_eventually_above204 hinj 324
  refine ⟨T,fun t ht hS=>?_⟩
  let x:=g^[t] n
  have h0 : 324 < x := hT t ht
  have h1 := hT (t+1) (by omega)
  rw [Function.iterate_succ_apply'] at h1
  change 324 < g x at h1
  have h2 := hT (t+2) (by omega)
  rw [show t+2=(t+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply'] at h2
  change 324 < g (g x) at h2
  obtain ⟨p,i,j,k,hp,hp3,hi,hx,hg,hbound⟩:=hS
  have hG : g x=2^k := hg
  have hOne := (prime_power_return210 (show 0 < x by omega) (by decide : Nat.Prime 2) hG).resolve_right (by omega)
  have hTwo := prime_power_second_return210 (show 0 < x by omega) (by decide : Nat.Prime 2) hG (by omega)
  rw [Function.iterate_succ_apply']
  rw [show t+2=(t+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact ⟨hOne,hTwo⟩

/-- Two consecutive dense pairs occur arbitrarily late in any
hypothetical injective trajectory. Otherwise the late classifications
force sparse/dense alternation; the sparse subsequence then strictly
decreases every two steps, impossible in natural numbers. -/
private def DenseRuns210 (n : ℕ) : Prop :=
  ∀ K : ℕ, ∃ t ≥ K, DensePair208 (g^[t] n) ∧ DensePair208 (g^[t+1] n)

theorem dense_runs210 {n : ℕ}
    (hinj : Function.Injective (fun t:ℕ=>g^[t] n)) : DenseRuns210 n := by
  obtain ⟨T,hT⟩:=arithmetic_escape208 hinj
  obtain ⟨S,hS⟩:=sparse_descent210 hinj
  intro K
  by_contra! H
  let N:=max T (max S K)
  have hNT : T ≤ N := le_max_left _ _
  have hNS : S ≤ N := (le_max_left S K).trans (le_max_right T _)
  have hNK : K ≤ N := (le_max_right S K).trans (le_max_right T _)
  have hExists : ∃ t≥N,SparsePair208 (g^[t] n) := by
    rcases (hT N hNT).1 with hD|hSp
    · have hNo : ¬DensePair208 (g^[N+1] n) := fun h=>H N hNK hD h
      exact ⟨N+1,by omega,((hT (N+1) (by omega)).1).resolve_left hNo⟩
    · exact ⟨N,le_rfl,hSp⟩
  obtain ⟨t,ht,hSp⟩:=hExists
  have hStep (v : ℕ) (hv : N ≤ v) (hV : SparsePair208 (g^[v] n)) :
      SparsePair208 (g^[v+2] n) ∧ g^[v+2] n < g^[v] n := by
    have hNoS : ¬SparsePair208 (g^[v+1] n) := by
      rw [Function.iterate_succ_apply']
      exact sparse_not_follow208 hV
    have hD := ((hT (v+1) (by omega)).1).resolve_right hNoS
    have hNoD : ¬DensePair208 (g^[v+2] n) := by
      intro h
      exact H (v+1) (by omega) hD (by simpa only [show v+1+1=v+2 by omega] using h)
    exact ⟨((hT (v+2) (by omega)).1).resolve_left hNoD,(hS v (by omega) hV).2⟩
  have hInd : ∀ k : ℕ, SparsePair208 (g^[t+2*k] n) ∧
      g^[t+2*k] n+k ≤ g^[t] n := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      have hStep' := hStep (t+2*k) (by omega) ih.1
      have E : t+2*(k+1)=t+2*k+2 := by omega
      rw [E]
      exact ⟨hStep'.1,by omega⟩
  have J := (hInd (g^[t] n+1)).2
  omega

/-- Exact transport of prime support across one step. A prime of the
image is new precisely when it divides exactly one of the ceiling
root and the square deficit. A common prime divides both. -/
theorem prime_flow212 {x m b p : ℕ} (hSum : x+b=m^2)
    (hG : g x=m*b) (hp : p.Prime) :
    (p ∣ g x ∧ p ∣ x ↔ p ∣ m ∧ p ∣ b) ∧
    (p ∣ g x ∧ ¬p ∣ x ↔ (p ∣ m ∧ ¬p ∣ b) ∨ (p ∣ b ∧ ¬p ∣ m)) := by
  have hM : p ∣ m ↔ p ∣ m^2 :=
    ⟨fun h=>h.trans (dvd_pow_self _ (by decide)), hp.dvd_of_dvd_pow⟩
  have hMB : p ∣ m → p ∣ b → p ∣ x := by
    intro hm hb
    have H := hM.mp hm
    rw [←hSum] at H
    exact (Nat.dvd_add_iff_left hb).mpr H
  have hMX : p ∣ m → p ∣ x → p ∣ b := by
    intro hm hx
    have H := hM.mp hm
    rw [←hSum] at H
    exact (Nat.dvd_add_iff_right hx).mpr H
  have hBX : p ∣ b → p ∣ x → p ∣ m := by
    intro hb hx
    apply hM.mpr
    rw [←hSum]
    exact Nat.dvd_add hx hb
  have hProd : p ∣ g x ↔ p ∣ m ∨ p ∣ b := by rw [hG];exact hp.dvd_mul
  constructor
  · constructor
    · rintro ⟨h,hx⟩
      rcases hProd.mp h with hm|hb
      · exact ⟨hm,hMX hm hx⟩
      · exact ⟨hBX hb hx,hb⟩
    · rintro ⟨hm,hb⟩
      exact ⟨hProd.mpr (Or.inl hm),hMB hm hb⟩
  · constructor
    · rintro ⟨h,hx⟩
      rcases hProd.mp h with hm|hb
      · exact Or.inl ⟨hm,fun hb=>hx (hMB hm hb)⟩
      · exact Or.inr ⟨hb,fun hm=>hx (hMB hm hb)⟩
    · rintro (⟨hm,hb⟩|⟨hb,hm⟩)
      · exact ⟨hProd.mpr (Or.inl hm),fun hx=>hb (hMX hm hx)⟩
      · exact ⟨hProd.mpr (Or.inr hb),fun hx=>hm (hBX hb hx)⟩

private def NoNewPrime212 (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ g x → p ∣ x

private def SamePrimeSupport212 (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ g x ↔ p ∣ x)

/-- A positive step introduces no prime exactly when the two factors
of its image have identical prime supports. -/
theorem no_new_prime_iff212 {x m b : ℕ} (hSum : x+b=m^2)
    (hG : g x=m*b) :
    NoNewPrime212 x ↔ ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ b) := by
  constructor
  · intro h p hp
    have hFlow := (prime_flow212 hSum hG hp).1
    constructor
    · intro hm
      have hY : p ∣ g x := by rw [hG];exact dvd_mul_of_dvd_left hm _
      exact (hFlow.mp ⟨hY,h p hp hY⟩).2
    · intro hb
      have hY : p ∣ g x := by rw [hG];exact dvd_mul_of_dvd_right hb _
      exact (hFlow.mp ⟨hY,h p hp hY⟩).1
  · intro h p hp hy
    by_contra hx
    rcases (prime_flow212 hSum hG hp).2.mp ⟨hy,hx⟩ with ⟨hm,hb⟩|⟨hb,hm⟩
    · exact hb ((h p hp).mp hm)
    · exact hm ((h p hp).mpr hb)

/-- If no new prime enters, the radical of the ceiling root
divides the square deficit. In the reduced primitive triple the same
radical divides the normalization gcd D. -/
theorem no_new_radical212 {x m b : ℕ} (hb : 0 < b)
    (hSum : x+b=m^2) (hG : g x=m*b) (hNo : NoNewPrime212 x) :
    UniqueFactorizationMonoid.radical m ∣ b := by
  apply (Nat.radical_dvd_iff (by omega : b ≠ 0)).mpr
  intro p hP
  obtain ⟨hp,hdvd,_⟩ := Nat.mem_primeFactors.mp hP
  exact Nat.mem_primeFactors.mpr ⟨hp,((no_new_prime_iff212 hSum hG).mp hNo p hp).mp hdvd,by omega⟩

/-- A squarefree ceiling root, unless followed immediately by a
square and then zero, must introduce a new prime. -/
theorem squarefree_root_new_prime212 {x m b : ℕ} (hm : 0 < m)
    (hb : 0 < b) (hCap : b ≤ 2*m-2)
    (hSum : x+b=m^2) (hG : g x=m*b) (hsf : Squarefree m)
    (hNo : NoNewPrime212 x) : b=m ∧ g (g x)=0 := by
  have hR := no_new_radical212 hb hSum hG hNo
  rw [Nat.radical_eq_prod_primeFactors,Nat.prod_primeFactors_of_squarefree hsf] at hR
  obtain ⟨k,hk⟩ := hR
  have hk1 : k=1 := by
    by_contra H
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all
    have J := Nat.mul_le_mul_left m hk2
    omega
  have hEq : b=m := by simp [hk,hk1]
  refine ⟨hEq,?_⟩
  rw [hG,hEq,←pow_two,g_sq]

/-- Exact universal obstruction on a no-new-prime expanding step:
after stripping the common squarefree radical, both repeated parts
lie in a strict multiplicative interval. -/
theorem radical_gap212 {x m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hCap : b ≤ 2*m-2) (hSum : x+b=m^2) (hG : g x=m*b)
    (hGrow : m < b) (hNo : NoNewPrime212 x) :
    ∃ R T U : ℕ, R=UniqueFactorizationMonoid.radical m ∧
      0 < R ∧ m=R*T ∧ b=R*U ∧ T < U ∧ U < 2*T ∧
      (∀ p : ℕ, p.Prime → p ∣ U → p ∣ m) := by
  let R := UniqueFactorizationMonoid.radical m
  have hR : 0 < R := Nat.radical_pos m
  have hRM : R ∣ m := UniqueFactorizationMonoid.radical_dvd_self
  have hRB : R ∣ b := no_new_radical212 hb hSum hG hNo
  obtain ⟨T,hT⟩ := hRM
  obtain ⟨U,hU⟩ := hRB
  refine ⟨R,T,U,rfl,hR,hT,hU,?_,?_,?_⟩
  · by_contra! H
    have J := Nat.mul_le_mul_left R H
    omega
  · by_contra! H
    have J := Nat.mul_le_mul_left R H
    have E : R*(2*T)=2*(R*T) := by ring
    omega
  · intro p hp hP
    have hPb : p ∣ b := hP.trans (by rw [hU];exact dvd_mul_left _ _)
    exact ((no_new_prime_iff212 hSum hG).mp hNo p hp).mpr hPb

/-- For a no-new-prime first image in the primitive additive triple,
every prime of C (and hence C itself when squarefree) divides the
normalizing divisor D. -/
theorem primitive_C_radical212 {x m D A B C : ℕ}
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B)
    (hABC : A+B=C) (hX : x=D*A) (hM : m^2=D*C)
    (hG : g x=m*(D*B)) (hNo : NoNewPrime212 x) :
    UniqueFactorizationMonoid.radical C ∣ D := by
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  apply (Nat.radical_dvd_iff (by omega : D ≠ 0)).mpr
  intro p hP
  obtain ⟨hp,hdvd,_⟩ := Nat.mem_primeFactors.mp hP
  have hPC : p ∣ m^2 := hdvd.trans (by rw [hM];exact dvd_mul_left _ _)
  have hPm := hp.dvd_of_dvd_pow hPC
  have hPg : p ∣ g x := by rw [hG];exact dvd_mul_of_dvd_left hPm _
  have hPx := hNo p hp hPg
  have hPb := ((no_new_prime_iff212 hSum hG).mp hNo p hp).mp hPm
  have hPD : p ∣ D := by
    by_contra hNot
    rw [hX] at hPx
    have hPA := (hp.dvd_mul.mp hPx).resolve_left hNot
    have hPB := (hp.dvd_mul.mp hPb).resolve_left hNot
    have hh := Nat.dvd_gcd hPA hPB
    rw [hcop.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  exact Nat.mem_primeFactors.mpr ⟨hp,hPD,by omega⟩

/-- If the reduced C is squarefree, no-new-prime transport forces
D=C, B=1 and a square image. This works even for a nonsquarefree root. -/
theorem primitive_C_squarefree212 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B))
    (hCap : D*B ≤ 2*m-2) (hNo : NoNewPrime212 x) (hSf : Squarefree C) :
    D=C ∧ B=1 ∧ g (g x)=0 := by
  have hR := primitive_C_radical212 hD hA hB hcop hABC hX hM hG hNo
  rw [Nat.radical_eq_prod_primeFactors,Nat.prod_primeFactors_of_squarefree hSf] at hR
  have hCm2 : C ∣ m^2 := by rw [hM];exact dvd_mul_left _ _
  have hCm : C ∣ m := hSf.isRadical 2 m hCm2
  obtain ⟨t,ht⟩ := hCm
  have hC : 0 < C := by omega
  have htpos : 0 < t := by
    by_contra! h
    have E : t=0 := by omega
    rw [E,mul_zero] at ht
    omega
  have hD' : D=C*t^2 := by
    have E : D*C=(C*t^2)*C := by rw [←hM,ht];ring
    exact Nat.eq_of_mul_eq_mul_right hC E
  have hTB : t*B < 2 := by
    by_contra! H
    have J := Nat.mul_le_mul_left (C*t) H
    have E : (C*t)*(t*B)=D*B := by rw [hD'];ring
    have E' : (C*t)*2=2*m := by rw [ht];ring
    omega
  have ht1 : t=1 := by
    have J := Nat.mul_le_mul_left t (show 1 ≤ B by omega)
    rw [mul_one] at J
    omega
  have hB1 : B=1 := by simpa [ht1] using show t*B=1 by have := Nat.mul_pos htpos hB; omega
  have hD1 : D=C := by simp [hD',ht1]
  have hM1 : m=C := by simp [ht,ht1]
  refine ⟨hD1,hB1,?_⟩
  rw [hG,hM1,hD1,hB1,mul_one,←pow_two,g_sq]

/-- Equal prime support and a squarefree reduced A force exactly
x=2. A divides m, A² divides D since A is coprime to C, and
D B² < 4C by the shell. Since A>=B, B=1 and A<=4. All primes of C
divide D, which excludes A=2,3,4 by the strict shell inequality.
For A=1 we have C=2 squarefree and the exact terminal pair. -/
theorem primitive_A_squarefree212 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B))
    (hCap : D*B ≤ 2*m-2)
    (hSame : SamePrimeSupport212 x) (hSf : Squarefree A) :
    x=2 ∧ g (g x)=0 := by
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  have hRadAm : UniqueFactorizationMonoid.radical A ∣ m := by
    apply (Nat.radical_dvd_iff (by omega : m ≠ 0)).mpr
    intro p hP
    obtain ⟨hp,hPA,_⟩ := Nat.mem_primeFactors.mp hP
    have hPx : p ∣ x := hPA.trans (by rw [hX];exact dvd_mul_left _ _)
    have hPg := (hSame p hp).mpr hPx
    have hPm := ((prime_flow212 hSum hG hp).1.mp ⟨hPg,hPx⟩).1
    exact Nat.mem_primeFactors.mpr ⟨hp,hPm,by omega⟩
  rw [Nat.radical_eq_prod_primeFactors,Nat.prod_primeFactors_of_squarefree hSf] at hRadAm
  have hAc : A.Coprime C := by rw [←hABC,add_comm];exact Nat.coprime_add_self_right.mpr hcop
  have hAD : A^2 ∣ D := by
    have H : A^2 ∣ m^2 := pow_dvd_pow_of_dvd hRadAm 2
    rw [hM] at H
    exact (hAc.pow_left 2).dvd_of_dvd_mul_right H
  have hADle := Nat.le_of_dvd hD hAD
  have hDB : D*B^2 < 4*C := by
    have E : (D*B)^2 = D*(D*B^2) := by ring
    have J : D*B < 2*m := by omega
    have K := Nat.pow_lt_pow_left J (by decide : 2 ≠ 0)
    have M : (2*m)^2=D*(4*C) := by calc
      _ = 4*m^2 := by ring
      _ = D*(4*C) := by rw [hM];ring
    rw [E,M] at K
    exact Nat.lt_of_mul_lt_mul_left K
  have hA2B : A^2*B^2 < 4*C := (Nat.mul_le_mul_right _ hADle).trans_lt hDB
  have hAB : B ≤ A := by
    by_contra! H
    have J := Nat.mul_lt_mul_of_pos_left H hD
    rw [←hX] at J
    have h4m : 4*m ≤ m^2+4 := by
      zify
      nlinarith [sq_nonneg ((m:ℤ)-2)]
    omega
  have hB1 : B=1 := by
    by_contra! H
    have hB2 : 2 ≤ B := by omega
    have hA2 : 2 ≤ A := by omega
    have J : 4 ≤ B^2 := Nat.pow_le_pow_left hB2 2
    have K : 4*A^2 ≤ A^2*B^2 := by simpa [mul_comm] using Nat.mul_le_mul_left (A^2) J
    have L : 2*A ≤ A^2 := by simpa [pow_two,mul_comm] using Nat.mul_le_mul_left A hA2
    omega
  have hAle : A ≤ 4 := by
    rw [hB1] at hA2B hABC
    norm_num at hA2B
    by_contra! H
    have J : 5*A ≤ A^2 := by simpa [mul_comm,pow_two] using Nat.mul_le_mul_left A H
    omega
  have hNo : NoNewPrime212 x := fun p hp=> (hSame p hp).mp
  have hRad := primitive_C_radical212 hD hA hB hcop hABC hX hM hG hNo
  have hPD (p : ℕ) (hp : p.Prime) (hPC : p ∣ C) : p ∣ D := by
    have hIncl := (Nat.radical_dvd_iff (by omega : D ≠ 0)).mp hRad
    exact (Nat.mem_primeFactors.mp (hIncl (Nat.mem_primeFactors.mpr ⟨hp,hPC,by omega⟩))).2.1
  have hA1 : A=1 := by
    by_contra H
    have hA2 : 2 ≤ A := by omega
    interval_cases A
    · have hC3 : C=3 := by omega
      have hThree : 3 ∣ D := hPD 3 (by decide) (by simp [hC3])
      have hTwelve : 12 ∣ D := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd (by simpa using hAD) hThree
      have hL := Nat.le_of_dvd hD hTwelve
      rw [hB1,hC3] at hDB
      norm_num at hDB
      omega
    · have hC4 : C=4 := by omega
      have hTwo : 2 ∣ D := hPD 2 (by decide) (by simp [hC4])
      have hEighteen : 18 ∣ D := (by decide : Nat.Coprime 9 2).mul_dvd_of_dvd_of_dvd (by simpa using hAD) hTwo
      have hL := Nat.le_of_dvd hD hEighteen
      rw [hB1,hC4] at hDB
      norm_num at hDB
      omega
    · have hC5 : C=5 := by omega
      have hFive : 5 ∣ D := hPD 5 (by decide) (by simp [hC5])
      have hEighty : 80 ∣ D := (by decide : Nat.Coprime 16 5).mul_dvd_of_dvd_of_dvd (by simpa using hAD) hFive
      have hL := Nat.le_of_dvd hD hEighty
      rw [hB1,hC5] at hDB
      norm_num at hDB
      omega
  have hC2 : C=2 := by omega
  have hSfC : Squarefree C := by rw [hC2];exact (by decide : Nat.Prime 2).squarefree
  obtain ⟨hDC,_,hZero⟩ := primitive_C_squarefree212 hm hD hA hB hcop hABC hX hM hG hCap hNo hSfC
  exact ⟨by simpa [hA1,hDC,hC2] using hX,hZero⟩


/-- The congruence g(x) ≡ m³ (mod x) controls not only the common
primes, but every common prime power, and indeed every divisor. -/
theorem common_power_divisibility212 {x m b d : ℕ}
    (hSum : x+b=m^2) (hG : g x=m*b) (hd : d ∣ x) :
    d ∣ g x ↔ d ∣ m^3 := by
  have E : m*x+g x=m^3 := by rw [hG,←Nat.mul_add,hSum];ring
  have H : d ∣ m*x := dvd_mul_of_dvd_right hd _
  rw [←E]
  exact Nat.dvd_add_iff_right H

theorem common_gcd212 (x : ℕ) :
    Nat.gcd x (g x)=Nat.gcd x (csqrt x ^ 3) := by
  let m:=csqrt x
  let b:=m^2-x
  have hSum : x+b=m^2 := by dsimp [b,m];have := (csqrt_bounds x).1;omega
  have hG : g x=m*b := rfl
  apply Nat.dvd_antisymm
  · have H := Nat.gcd_dvd_left x (g x)
    exact Nat.dvd_gcd H ((common_power_divisibility212 hSum hG H).mp (Nat.gcd_dvd_right _ _))
  · have H := Nat.gcd_dvd_left x (m^3)
    exact Nat.dvd_gcd H ((common_power_divisibility212 hSum hG H).mpr (Nat.gcd_dvd_right _ _))

/-- A common divisor across an entire orbit window can be tested
using only the first entry and the cubes of all intervening roots. -/
theorem common_divisor_window212 (n d len : ℕ) :
    (∀ i ≤ len, d ∣ g^[i] n) ↔
      d ∣ n ∧ ∀ i < len,d ∣ csqrt (g^[i] n)^3 := by
  induction len with
  | zero =>
    simp
  | succ len ih =>
    constructor
    · intro h
      have hh := ih.mp (fun i hi=>h i (by omega))
      refine ⟨hh.1,fun i hi=>?_⟩
      by_cases hlt : i < len
      · exact hh.2 i hlt
      · have hD := h i (by omega)
        have hN := h (i+1) (by omega)
        rw [Function.iterate_succ_apply'] at hN
        have hBoth := Nat.dvd_gcd hD hN
        rw [common_gcd212] at hBoth
        exact hBoth.trans (Nat.gcd_dvd_right _ _)
    · rintro ⟨h0,hroot⟩ i hi
      have hh := ih.mpr ⟨h0,fun j hj=>hroot j (by omega)⟩
      by_cases hlt : i ≤ len
      · exact hh i hlt
      · have hE : i=len+1 := by omega
        have H := Nat.dvd_gcd (hh len le_rfl) (hroot len (by omega))
        rw [←common_gcd212] at H
        rw [hE,Function.iterate_succ_apply']
        exact H.trans (Nat.gcd_dvd_right _ _)

private def PrimeTransport212 (n : ℕ) : Prop :=
  ∀ t : ℕ, let x:=g^[t] n
    let m:=csqrt x
    let b:=m^2-x
    (Squarefree m → ¬NoNewPrime212 x) ∧
    (∀ D A B C : ℕ, 0 < D → 0 < A → 0 < B → A.Coprime B →
      A+B=C → x=D*A → m^2=D*C → b=D*B →
      Squarefree C → ¬NoNewPrime212 x) ∧
    (∀ D A B C : ℕ, 0 < D → 0 < A → 0 < B → A.Coprime B →
      A+B=C → x=D*A → m^2=D*C → b=D*B →
      Squarefree A → ¬SamePrimeSupport212 x)

private theorem injective_prime_transport212 {n : ℕ}
    (hinj : Function.Injective (fun t:ℕ=>g^[t] n)) : PrimeTransport212 n := by
  have hPos (t : ℕ) : 0 < g^[t] n := by
    by_contra! h
    have E : g^[t] n=0 := by omega
    have E' : g^[t+1] n=0 := by rw [Function.iterate_succ_apply',E,g_zero]
    have K:=hinj (E.trans E'.symm)
    omega
  intro t
  dsimp only
  let x:=g^[t] n
  let m:=csqrt x
  let b:=m^2-x
  have hx : 0 < x := hPos t
  have hhi : x ≤ m^2 := (csqrt_bounds x).1
  have hlo : (m-1)^2 < x := (csqrt_bounds x).2 hx
  have hm : 0 < m := by
    by_contra! h
    have E : m=0 := by omega
    rw [E] at hhi
    omega
  have hG : g x=m*b := rfl
  have hg : 0 < g x := by simpa [x,Function.iterate_succ_apply'] using hPos (t+1)
  have hgg : 0 < g (g x) := by
    simpa [x,show t+2=(t+1)+1 by omega,Function.iterate_succ_apply'] using hPos (t+2)
  have hb : 0 < b := by
    by_contra! H
    have E : b=0 := by omega
    rw [hG,E,mul_zero] at hg
    omega
  have hSum : x+b=m^2 := by dsimp [b];omega
  have E : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hCap : b ≤ 2*m-2 := by omega
  refine ⟨?_,?_,?_⟩
  · intro hsf hNo
    have H := (squarefree_root_new_prime212 hm hb hCap hSum hG hsf hNo).2
    omega
  · intro D A B C hD hA hB hcop hABC hX hM hBB hSf hNo
    change x=D*A at hX
    change m^2=D*C at hM
    change b=D*B at hBB
    change NoNewPrime212 x at hNo
    have hg' : g x=m*(D*B) := by rw [hG,hBB]
    have hCap' : D*B ≤ 2*m-2 := by rwa [←hBB]
    have H := (primitive_C_squarefree212 hm hD hA hB hcop hABC hX hM hg' hCap' hNo hSf).2.2
    exact (Nat.ne_of_gt hgg) H
  · intro D A B C hD hA hB hcop hABC hX hM hBB hSf hSame
    change x=D*A at hX
    change m^2=D*C at hM
    change b=D*B at hBB
    change SamePrimeSupport212 x at hSame
    have hg' : g x=m*(D*B) := by rw [hG,hBB]
    have hCap' : D*B ≤ 2*m-2 := by rwa [←hBB]
    have H := (primitive_A_squarefree212 hm hD hA hB hcop hABC hX hM hg' hCap' hSame hSf).2
    exact (Nat.ne_of_gt hgg) H


/-- Two uniform shell inequalities for every positive primitive
triple of a positive step. -/
private theorem primitive_shell214 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hCap : D*B ≤ 2*m-2) :
    B ≤ A ∧ D*B^2 < 4*C := by
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  have hAB : B ≤ A := by
    by_contra! H
    have J := Nat.mul_lt_mul_of_pos_left H hD
    rw [←hX] at J
    have h4m : 4*m ≤ m^2+4 := by
      zify
      nlinarith [sq_nonneg ((m:ℤ)-2)]
    omega
  have hDB : D*B^2 < 4*C := by
    have E : (D*B)^2 = D*(D*B^2) := by ring
    have J : D*B < 2*m := by omega
    have K := Nat.pow_lt_pow_left J (by decide : 2 ≠ 0)
    have M : (2*m)^2=D*(4*C) := by calc
      _ = 4*m^2 := by ring
      _ = D*(4*C) := by rw [hM];ring
    rw [E,M] at K
    exact Nat.lt_of_mul_lt_mul_left K
  exact ⟨hAB,hDB⟩

/-- If no new prime enters, each prime of B already divides m,
and every prime of C divides the common normalization D. The two
radicals are coprime, so their contributions multiply. -/
theorem primitive_no_new_radical214 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hNo : NoNewPrime212 x) :
    let RB:=UniqueFactorizationMonoid.radical B
    let RC:=UniqueFactorizationMonoid.radical C
    RB^2*RC ∣ D ∧ RB^2*RC*B^2 < 4*C := by
  let RB:=UniqueFactorizationMonoid.radical B
  let RC:=UniqueFactorizationMonoid.radical C
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  have hRBm : RB ∣ m := by
    apply (Nat.radical_dvd_iff (by omega : m ≠ 0)).mpr
    intro p hP
    obtain ⟨hp,hdvd,_⟩ := Nat.mem_primeFactors.mp hP
    have hPb : p ∣ D*B := hdvd.trans (dvd_mul_left _ _)
    have hPg : p ∣ g x := by rw [hG];exact dvd_mul_of_dvd_right hPb _
    have hPx := hNo p hp hPg
    have hPm := ((prime_flow212 hSum hG hp).1.mp ⟨hPg,hPx⟩).1
    exact Nat.mem_primeFactors.mpr ⟨hp,hPm,by omega⟩
  have hBC : B.Coprime C := by rw [←hABC];exact Nat.coprime_add_self_right.mpr hcop.symm
  have hRBC : RB.Coprime C := Nat.Coprime.of_dvd_left UniqueFactorizationMonoid.radical_dvd_self hBC
  have hRB2 : RB^2 ∣ D := by
    have H := pow_dvd_pow_of_dvd hRBm 2
    rw [hM] at H
    exact (hRBC.pow_left 2).dvd_of_dvd_mul_right H
  have hRCD : RC∣D := primitive_C_radical212 hD hA hB hcop hABC hX hM hG hNo
  have hRCop : (RB^2).Coprime RC := Nat.Coprime.of_dvd_right UniqueFactorizationMonoid.radical_dvd_self (hRBC.pow_left 2)
  have hDiv := hRCop.mul_dvd_of_dvd_of_dvd hRB2 hRCD
  have hShell := (primitive_shell214 hm hD hABC hX hM hCap).2
  exact ⟨hDiv,(Nat.mul_le_mul_right _ (Nat.le_of_dvd hD hDiv)).trans_lt hShell⟩

/-- Equal support strengthens the radical bound by the entire
radical of A squared. This is a joint divisibility, not merely
three separate lower bounds. -/
theorem primitive_equal_radical214 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hSame : SamePrimeSupport212 x) :
    let RA:=UniqueFactorizationMonoid.radical A
    let RB:=UniqueFactorizationMonoid.radical B
    let RC:=UniqueFactorizationMonoid.radical C
    (RA*RB)^2*RC ∣ D ∧ (RA*RB)^2*RC*B^2 < 4*C := by
  let RA:=UniqueFactorizationMonoid.radical A
  let RB:=UniqueFactorizationMonoid.radical B
  let RC:=UniqueFactorizationMonoid.radical C
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  have hNo : NoNewPrime212 x := fun p hp=>(hSame p hp).mp
  have hRA : RA ∣ m := by
    apply (Nat.radical_dvd_iff (by omega : m ≠ 0)).mpr
    intro p hP
    obtain ⟨hp,hdvd,_⟩:=Nat.mem_primeFactors.mp hP
    have hPx : p ∣ x := hdvd.trans (by rw [hX];exact dvd_mul_left _ _)
    have hPg := (hSame p hp).mpr hPx
    have hPm := ((prime_flow212 hSum hG hp).1.mp ⟨hPg,hPx⟩).1
    exact Nat.mem_primeFactors.mpr ⟨hp,hPm,by omega⟩
  have hRB : RB ∣ m := by
    apply (Nat.radical_dvd_iff (by omega : m ≠ 0)).mpr
    intro p hP
    obtain ⟨hp,hdvd,_⟩:=Nat.mem_primeFactors.mp hP
    have hPb : p ∣ D*B := hdvd.trans (dvd_mul_left _ _)
    have hPg : p ∣ g x := by rw [hG];exact dvd_mul_of_dvd_right hPb _
    have hPx := hNo p hp hPg
    have hPm := ((prime_flow212 hSum hG hp).1.mp ⟨hPg,hPx⟩).1
    exact Nat.mem_primeFactors.mpr ⟨hp,hPm,by omega⟩
  have hRAD : RA∣A := UniqueFactorizationMonoid.radical_dvd_self
  have hRBD : RB∣B := UniqueFactorizationMonoid.radical_dvd_self
  have hRCD : RC∣C := UniqueFactorizationMonoid.radical_dvd_self
  have hRAB : RA.Coprime RB := Nat.Coprime.of_dvd hRAD hRBD hcop
  have hAm : RA*RB∣m := hRAB.mul_dvd_of_dvd_of_dvd hRA hRB
  have hAC : A.Coprime C := by rw [←hABC,add_comm];exact Nat.coprime_add_self_right.mpr hcop
  have hBC : B.Coprime C := by rw [←hABC];exact Nat.coprime_add_self_right.mpr hcop.symm
  have hRABC : (RA*RB).Coprime C := Nat.Coprime.mul_left (Nat.Coprime.of_dvd_left hRAD hAC) (Nat.Coprime.of_dvd_left hRBD hBC)
  have hD2 : (RA*RB)^2∣D := by
    have H := pow_dvd_pow_of_dvd hAm 2
    rw [hM] at H
    exact (hRABC.pow_left 2).dvd_of_dvd_mul_right H
  have hRC := primitive_C_radical212 hD hA hB hcop hABC hX hM hG hNo
  have hRABRC : ((RA*RB)^2).Coprime RC := Nat.Coprime.of_dvd_right hRCD (hRABC.pow_left 2)
  have hDiv := hRABRC.mul_dvd_of_dvd_of_dvd hD2 hRC
  have hShell := (primitive_shell214 hm hD hABC hX hM hCap).2
  exact ⟨hDiv,(Nat.mul_le_mul_right _ (Nat.le_of_dvd hD hDiv)).trans_lt hShell⟩

/-- If the radical-square of A is at least A, equal support already
forces B=1. This numerical restriction does not require A cube-free. -/
theorem equal_radical_B_one214 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hSame : SamePrimeSupport212 x)
    (hRad : A ≤ UniqueFactorizationMonoid.radical A ^2) :
    B=1 := by
  let RA:=UniqueFactorizationMonoid.radical A
  let RB:=UniqueFactorizationMonoid.radical B
  let RC:=UniqueFactorizationMonoid.radical C
  have hRadI := (primitive_equal_radical214 hm hD hA hB hcop hABC hX hM hG hCap hSame).2
  change (RA*RB)^2*RC*B^2 < 4*C at hRadI
  have hBA := (primitive_shell214 hm hD hABC hX hM hCap).1
  have hRB : 0 < RB := Nat.radical_pos B
  have hRC : 2 ≤ RC := Nat.two_le_radical_iff.mpr (by omega)
  have hRAle : RA ≤ RA*RB := by
    simpa using Nat.mul_le_mul_left RA (show 1 ≤ RB by omega)
  have hSq := Nat.pow_le_pow_left hRAle 2
  have hAL : A ≤(RA*RB)^2 := hRad.trans hSq
  by_contra H
  have hB2 : 2 ≤ B := by omega
  have J := Nat.mul_le_mul hAL hRC
  have K : 4 ≤ B^2 := Nat.pow_le_pow_left hB2 2
  have L := Nat.mul_le_mul J K
  nlinarith only[L,hRadI,hBA,hABC]

/-- Every equal-support positive primitive step whose A divides
its radical squared (equivalently, A is cube-free) is the
terminal example 2→4→0. The possibility B=1 is settled by
the small radical of C, not a finite search cutoff. -/
theorem primitive_A_cubefree214 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hSame : SamePrimeSupport212 x)
    (hCub : A∣UniqueFactorizationMonoid.radical A ^2) :
    x=2 ∧ g (g x)=0 := by
  let RA:=UniqueFactorizationMonoid.radical A
  let RB:=UniqueFactorizationMonoid.radical B
  let RC:=UniqueFactorizationMonoid.radical C
  by_cases hSmall : A ≤ 3
  · have hSf : Squarefree A := by
      interval_cases A
      · exact squarefree_one
      · exact (by decide : Nat.Prime 2).squarefree
      · exact (by decide : Nat.Prime 3).squarefree
    exact primitive_A_squarefree212 hm hD hA hB hcop hABC hX hM hG hCap hSame hSf
  · have hA4 : 4 ≤ A := by omega
    have hRA : 0 < RA := Nat.radical_pos A
    have hRB : 0 < RB := Nat.radical_pos B
    have hRC : 2 ≤ RC := Nat.two_le_radical_iff.mpr (by omega)
    have hCubLe := Nat.le_of_dvd (pow_pos hRA 2) hCub
    have hB1 := equal_radical_B_one214 hm hD hA hB hcop hABC hX hM hG hCap hSame hCubLe
    have hRB1 : RB=1 := by simp [RB,hB1]
    have hRadI := (primitive_equal_radical214 hm hD hA hB hcop hABC hX hM hG hCap hSame).2
    change (RA*RB)^2*RC*B^2 < 4*C at hRadI
    rw [hB1,hRB1,mul_one] at hRadI
    norm_num at hRadI
    obtain ⟨M,hME⟩:=hCub
    have hMpos : 0 < M := by
      by_contra! H
      have E : M=0 := by omega
      change RA^2=A*M at hME
      rw [E,mul_zero] at hME
      exact (pow_ne_zero _ (by omega : RA ≠ 0)) hME
    have hMR : M*RC ≤ 4 := by
      by_contra! H
      have J := Nat.mul_le_mul_left A H
      change RA^2=A*M at hME
      rw [hME] at hRadI
      nlinarith only[J,hRadI,hABC,hB1,hA4]
    have hRCle : RC ≤ 4 := by
      have J := Nat.mul_le_mul_right RC (show 1 ≤ M by omega)
      rw [one_mul] at J
      omega
    have hSfRC : Squarefree RC := UniqueFactorizationMonoid.squarefree_radical
    have hRCase : RC=2 ∨ RC=3 := by
      rcases (show RC=2 ∨ RC=3 ∨ RC=4 by omega) with E|E|E
      · exact Or.inl E
      · exact Or.inr E
      · rw [E] at hSfRC
        exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hSfRC 2 (by decide)) (by decide))
    have hRPrime (p : ℕ) (hp : p.Prime) (hPC : p∣C) : p∣RC := by
      have hP : p∈C.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hPC,by omega⟩
      have hP' : p∈RC.primeFactors := by rw [Nat.primeFactors_radical];exact hP
      exact Nat.dvd_of_mem_primeFactors hP'
    have hRCD : RC∣C := UniqueFactorizationMonoid.radical_dvd_self
    have hRAD : RA∣A := UniqueFactorizationMonoid.radical_dvd_self
    have hAC : A.Coprime C := by rw [←hABC,add_comm];exact Nat.coprime_add_self_right.mpr hcop
    have hA1 : M=1 := by
      rcases hRCase with E|E
      · rw [E] at hMR
        have hMle : M ≤ 2 := by omega
        by_contra H
        have HM : M=2 := by omega
        have h2C : 2∣C := by rwa [E] at hRCD
        have h2RA : 2∣RA := by
          apply (by decide : Nat.Prime 2).dvd_of_dvd_pow
          change RA^2=A*M at hME
          rw [hME,HM]
          exact dvd_mul_left _ _
        exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (h2RA.trans hRAD) h2C) hAC
      · rw [E] at hMR
        omega
    have hASq : A=RA^2 := by
      change RA^2=A*M at hME
      simpa [hA1] using hME.symm
    exfalso
    rcases hRCase with E|E
    · have hPow : C=2^C.primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        intro p hp hpd
        have H := hRPrime p hp hpd
        rw [E] at H
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp H with H|H
        · have := hp.two_le;omega
        · exact H
      have hExp : 2 ≤ C.primeFactorsList.length := by
        by_contra! H
        have K := Nat.pow_le_pow_right (by decide : 0 < 2) (show C.primeFactorsList.length ≤ 1 by omega)
        rw [←hPow] at K
        norm_num at K
        omega
      have h4C : 4∣C := by rw [hPow];exact Nat.pow_dvd_pow 2 hExp
      have hMod := Nat.mod_eq_zero_of_dvd h4C
      have hSq : RA^2%4=0 ∨ RA^2%4=1 := by
        rw [Nat.pow_mod]
        let t:=RA%4
        change t^2%4=0 ∨ t^2%4=1
        have ht : t < 4 := Nat.mod_lt RA (by decide)
        interval_cases t <;> decide
      omega
    · have h3C : 3∣C := by rwa [E] at hRCD
      have hMod := Nat.mod_eq_zero_of_dvd h3C
      have hSq : RA^2%3=0 ∨ RA^2%3=1 := by
        rw [Nat.pow_mod]
        let t:=RA%3
        change t^2%3=0 ∨ t^2%3=1
        have ht : t < 3 := Nat.mod_lt RA (by decide)
        interval_cases t <;> decide
      omega


/-- If the original deficit lies at least one full integer below
half the root, a second iterate is strictly smaller, uniformly.
The exact upper-square shell improves the coarse multiplicative cap. -/
theorem second_return_gap214 {x a b : ℕ} (hb : 0 < b)
    (hGap : 2*b+2 ≤ a) (hSum : x+b=a^2) (hG : g x=a*b) :
    g (g x) < x := by
  let y:=a*b
  let m:=csqrt y
  have ha : 0 < a := by omega
  have hy : 0 < y := Nat.mul_pos ha hb
  have hhi : y ≤ m^2 := (csqrt_bounds y).1
  have hlo : (m-1)^2 < y := (csqrt_bounds y).2 hy
  have hm : 0 < m := by
    by_contra! H
    have E:m=0 := by omega
    rw [E] at hhi
    omega
  have hSq : (2*a-b)^2 ≥ 4*y := by
    have J := Nat.mul_le_mul_left a (show 2*b ≤ a by omega)
    dsimp [y]
    zify [show b ≤ 2*a by omega] at J ⊢
    nlinarith only[J,sq_nonneg (b:ℤ)]
  have hMbound : 2*m+b ≤ 2*a+1 := by
    by_contra! H
    have hL : 2*a-b ≤ 2*(m-1) := by omega
    have J := Nat.pow_le_pow_left hL 2
    have K := Nat.mul_lt_mul_of_pos_left hlo (by decide : 0 < 4)
    nlinarith only[J,K,hSq]
  have hShell : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hCap : m^2-y ≤ 2*m-2 := by omega
  have hG2 : g y=m*(m^2-y) := rfl
  have hU := Nat.mul_le_mul_left m hCap
  have hE : m*(2*m-2)+2*m=2*m^2 := by
    zify [show 2 ≤ 2*m by omega]
    ring
  have hLower : m^2+2 ≤ y+2*m := by omega
  have hYG : g y+4 ≤ 2*y+2*m := by omega
  have hMargin : 2*y+2*a ≤ a^2 := by
    dsimp [y]
    have J := Nat.mul_le_mul_left a hGap
    nlinarith only[J]
  rw [hG]
  change g y < x
  omega

/-- The half-root boundary also strictly returns if the first
image is divisible by eight; this extends the dyadic-power proof
to arbitrary positive images with the same modular obstruction. -/
theorem second_return_mod8_214 {x a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hHalf : 2*b ≤ a) (hSum : x+b=a^2) (hG : g x=a*b)
    (h8 : 8∣g x) : g (g x) < x := by
  let y:=a*b
  have hy : 0 < y := Nat.mul_pos ha hb
  have hY : 2*y ≤ a^2 := by dsimp [y];nlinarith only[Nat.mul_le_mul_left a hHalf]
  let m:=csqrt y
  have hhi : y ≤ m^2 := (csqrt_bounds y).1
  have hlo : (m-1)^2 < y := (csqrt_bounds y).2 hy
  have hm : 0 < m := by
    by_contra! H
    have E : m=0 := by omega
    rw [E] at hhi
    omega
  have hG2 : g y=m*(m^2-y) := rfl
  rw [hG] at h8
  change 8∣y at h8
  have hMod := Nat.mod_eq_zero_of_dvd h8
  have hGap : (m-1)^2+4 ≤ y := by
    have H := square_mod8_210 (m-1)
    omega
  have hB : b < m := by
    by_contra! H
    have J := Nat.pow_le_pow_left H 2
    have K := Nat.mul_le_mul_left b hHalf
    dsimp [y] at hhi
    nlinarith only[J,K,hhi,pow_pos hb 2]
  have hShell : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hm3 : 3 ≤ m := by
    have h8y := Nat.le_of_dvd hy h8
    by_contra! H
    have J : m^2 ≤ 4 := Nat.pow_le_pow_left (by omega : m ≤ 2) 2
    omega
  have hCap : m^2-y ≤ 2*m-5 := by omega
  have hU := Nat.mul_le_mul_left m hCap
  have hE : m*(2*m-5)+5*m=2*m^2 := by
    zify [show 5 ≤ 2*m by omega]
    ring
  have hBelow : g y+b < 2*y := by omega
  rw [hG]
  change g y < x
  omega

/-- No-new-prime transport forces strict return in two steps
throughout the entire half-root deficit region. At the two
boundary gaps, the common radical excludes gap one and forces
divisibility by eight at gap zero. -/
theorem no_new_half_return214 {x a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hHalf : 2*b ≤ a) (hSum : x+b=a^2) (hG : g x=a*b)
    (hNo : NoNewPrime212 x) : g (g x) < x := by
  by_cases H : 2*b+2 ≤ a
  · exact second_return_gap214 hb H hSum hG
  by_cases hGap1 : a=2*b+1
  · obtain ⟨p,hp,hpa⟩:=Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    have hpb := ((no_new_prime_iff212 hSum hG).mp hNo p hp).mp hpa
    have hd := Nat.dvd_sub hpa (dvd_mul_of_dvd_right hpb 2)
    rw [show a-2*b=1 by omega] at hd
    exact False.elim (hp.not_dvd_one hd)
  · have hEq : a=2*b := by omega
    have h2a : 2∣a := ⟨b,hEq⟩
    have h2b := ((no_new_prime_iff212 hSum hG).mp hNo 2 (by decide)).mp h2a
    obtain ⟨j,hj⟩:=h2b
    have h8 : 8∣g x := by
      refine ⟨j^2,?_⟩
      rw [hG,hEq,hj]
      ring
    exact second_return_mod8_214 ha hb hHalf hSum hG h8

/-- A root with prime-power repeated part and no other root prime
below twice that part cannot retain its support and expand.
Every positive no-new-prime step in this class returns below x
in two steps (the equality b=m case hits zero). -/
theorem sparse_repeated_root214 {x m b p e : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hCap : b ≤ 2*m-2) (hSum : x+b=m^2)
    (hG : g x=m*b) (hp : p.Prime)
    (hM : m=UniqueFactorizationMonoid.radical m*p^e)
    (hOther : ∀ q : ℕ, q.Prime → q∣m → q ≠ p → 2*p^e ≤ q)
    (hNo : NoNewPrime212 x) : g (g x) < x := by
  let R:=UniqueFactorizationMonoid.radical m
  let T:=p^e
  have hR : 0 < R := Nat.radical_pos m
  have hT : 0 < T := pow_pos hp.pos _
  have hM' : m=R*T := hM
  have hRB : R∣b := no_new_radical212 hb hSum hG hNo
  obtain ⟨U,hU⟩:=hRB
  have hUpos : 0 < U := by
    by_contra! H
    have E : U=0 := by omega
    rw [E,mul_zero] at hU
    omega
  have hULT : U < 2*T := by
    by_contra! H
    have J := Nat.mul_le_mul_left R H
    have E : R*(2*T)=2*m := by rw [hM'];ring
    omega
  have hPU : ∀ q : ℕ, q.Prime → q∣U → q=p := by
    intro q hq hqU
    by_contra H
    have hqb : q∣b := hqU.trans (by rw [hU];exact dvd_mul_left _ _)
    have hqm := ((no_new_prime_iff212 hSum hG).mp hNo q hq).mpr hqb
    have hqT := hOther q hq hqm H
    have hqUle := Nat.le_of_dvd hUpos hqU
    change 2*T ≤ q at hqT
    omega
  have hPow : U=p^U.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    exact hPU q hq hd
  let j:=U.primeFactorsList.length
  have hjEq : U=p^j := hPow
  have hj : j ≤ e := by
    by_contra! H
    have J : p^(e+1) ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_succ,←hjEq] at J
    have K := Nat.mul_le_mul_left T hp.two_le
    change T*2 ≤ T*p at K
    rw [←show T=p^e from rfl] at J
    omega
  rcases hj.eq_or_lt with E|hlt
  · have hUT : U=T := by rw [hjEq,E]
    have hEq : b=m := by rw [hU,hM',hUT]
    rw [hG,hEq,←pow_two,g_sq]
    have H : 0 < x := by
      by_contra! H
      have E : x=0 := by omega
      rw [E,g_zero] at hG
      exact (Nat.ne_of_gt (Nat.mul_pos hm hb)) hG.symm
    exact H
  · have J : p^(j+1) ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_succ,←hjEq] at J
    have K := Nat.mul_le_mul_left U hp.two_le
    have L : 2*U ≤ T := by dsimp [T];omega
    have M := Nat.mul_le_mul_left R L
    have E : R*(2*U)=2*b := by rw [hU];ring
    have hHalf : 2*b ≤ m := by omega
    exact no_new_half_return214 hm hb hHalf hSum hG hNo


/-- Divisibility by the square of one's radical is exactly the
usual cube-free restriction, stated in prime-factorization form. -/
theorem cubefree_radical_square214 (A : ℕ) (hA : 0 < A) :
    (∀ p : ℕ, p.Prime → A.factorization p ≤ 2) ↔
      A∣UniqueFactorizationMonoid.radical A ^2 := by
  let R:=UniqueFactorizationMonoid.radical A
  have hR : 0 < R := Nat.radical_pos A
  have hR2 : 0 < R^2 := pow_pos hR 2
  have hSf : Squarefree R := UniqueFactorizationMonoid.squarefree_radical
  change (∀ p : ℕ,p.Prime → A.factorization p ≤ 2) ↔ A∣R^2
  rw [←Nat.factorization_le_iff_dvd hA.ne' hR2.ne']
  constructor
  · intro H p
    by_cases hp : p.Prime
    · by_cases hPA : p∣A
      · have hPR : p∣R := by
          have hpA : p∈A.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hPA,hA.ne'⟩
          have hpR : p∈R.primeFactors := by rw [Nat.primeFactors_radical];exact hpA
          exact Nat.dvd_of_mem_primeFactors hpR
        have hPR2 : p^2∣R^2 := pow_dvd_pow_of_dvd hPR 2
        have J := (hp.pow_dvd_iff_le_factorization hR2.ne').mp hPR2
        exact (H p hp).trans J
      · rw [Nat.factorization_eq_zero_of_not_dvd hPA]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · intro H p hp
    have H' := H p
    have J := (Nat.squarefree_iff_factorization_le_one hR.ne').mp hSf p
    rw [Nat.factorization_pow] at H'
    simp only [Finsupp.smul_apply,smul_eq_mul] at H'
    omega


/-- If the entire reduced C divides D, the square identity and
the shell force the unique scale D=C and B=1. -/
theorem primitive_C_dvd_terminal217 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hABC : A+B=C) (hX : x=D*A) (hM : m^2=D*C)
    (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2) (hCD : C∣D) :
    D=C ∧ B=1 ∧ g (g x)=0 := by
  have hC : 0 < C := by omega
  have hC2 : C^2∣m^2 := by
    rw [hM,pow_two]
    exact mul_dvd_mul hCD (dvd_refl _)
  have hCm : C∣m := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hC2
  obtain ⟨t,ht⟩:=hCm
  have htpos : 0 < t := by
    by_contra! h
    have E : t=0 := by omega
    rw [E,mul_zero] at ht
    omega
  have hD' : D=C*t^2 := by
    have E : D*C=(C*t^2)*C := by rw [←hM,ht];ring
    exact Nat.eq_of_mul_eq_mul_right hC E
  have hTB : t*B < 2 := by
    by_contra! H
    have J := Nat.mul_le_mul_left (C*t) H
    have E : (C*t)*(t*B)=D*B := by rw [hD'];ring
    have E' : (C*t)*2=2*m := by rw [ht];ring
    omega
  have ht1 : t=1 := by
    have J := Nat.mul_le_mul_left t (show 1 ≤ B by omega)
    rw [mul_one] at J
    omega
  have hB1 : B=1 := by simpa [ht1] using show t*B=1 by have := Nat.mul_pos htpos hB; omega
  have hD1 : D=C := by simp [hD',ht1]
  have hM1 : m=C := by simp [ht,ht1]
  refine ⟨hD1,hB1,?_⟩
  rw [hG,hM1,hD1,hB1,mul_one,←pow_two,g_sq]

/-- Every deficient prime valuation in C versus D has positive
D valuation, and the difference is a positive even integer. -/
theorem primitive_C_defect217 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hNo : NoNewPrime212 x) :
    ∀ p : ℕ,C.factorization p > D.factorization p →
      p.Prime ∧ 1 ≤ D.factorization p ∧ D.factorization p+2 ≤ C.factorization p ∧
      (C.factorization p-D.factorization p)%2=0 ∧ p^3∣C := by
  intro p hDef
  have hC : 0 < C := by omega
  have hp : p.Prime := by
    by_contra H
    rw [Nat.factorization_eq_zero_of_not_prime _ H] at hDef
    omega
  have hPC : p∣C := by
    by_contra H
    rw [Nat.factorization_eq_zero_of_not_dvd H] at hDef
    omega
  have hR:=primitive_C_radical212 hD hA hB hcop hABC hX hM hG hNo
  have hPD : p∣D := by
    have hIncl := (Nat.radical_dvd_iff hD.ne').mp hR
    exact (Nat.mem_primeFactors.mp (hIncl (Nat.mem_primeFactors.mpr ⟨hp,hPC,hC.ne'⟩))).2.1
  have hd : 1 ≤ D.factorization p := (hp.pow_dvd_iff_le_factorization hD.ne').mp (by simpa using hPD)
  have he := congrArg (fun N : ℕ=>N.factorization p) hM
  rw [Nat.factorization_pow,Nat.factorization_mul hD.ne' hC.ne'] at he
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at he
  have h3 : 3 ≤ C.factorization p := by omega
  exact ⟨hp,hd,by omega,by omega,(hp.pow_dvd_iff_le_factorization hC.ne').mpr h3⟩

/-- A nonterminal no-new-prime step forces a cube divisor of C.
This excludes the entire cube-free primitive denominator branch,
even without equality of the adjacent prime supports. -/
theorem primitive_C_cubefree217 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hNo : NoNewPrime212 x) :
    (∀ p : ℕ,p.Prime → C.factorization p ≤ 2) →
      D=C ∧ B=1 ∧ g (g x)=0 := by
  intro hCub
  have hC : 0 < C := by omega
  have hCD : C∣D := by
    apply (Nat.factorization_le_iff_dvd hC.ne' hD.ne').mp
    intro p
    by_contra! hDef
    obtain ⟨hp,hD1,hDiff,_,_⟩ := primitive_C_defect217 hm hD hA hB hcop hABC hX hM hG hNo p hDef
    have h2 := hCub p hp
    omega
  exact primitive_C_dvd_terminal217 hm hD hA hB hABC hX hM hG hCap hCD

theorem primitive_C_cube_witness217 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2)
    (hNo : NoNewPrime212 x) (hNot : g (g x) ≠ 0) :
    ∃ p : ℕ,p.Prime ∧ 1 ≤ D.factorization p ∧
      D.factorization p+2 ≤ C.factorization p ∧
      (C.factorization p-D.factorization p)%2=0 ∧ p^3∣C := by
  have hC : 0 < C := by omega
  have hCD : ¬C∣D := by
    intro H
    exact hNot (primitive_C_dvd_terminal217 hm hD hA hB hABC hX hM hG hCap H).2.2
  rw [←Nat.factorization_le_iff_dvd hC.ne' hD.ne'] at hCD
  change ¬∀ p : ℕ,C.factorization p ≤ D.factorization p at hCD
  push Not at hCD
  obtain ⟨p,hp⟩:=hCD
  exact ⟨p,primitive_C_defect217 hm hD hA hB hcop hABC hX hM hG hNo p hp⟩


/-- A deficient denominator prime witnesses more than doubled
valuation in the actual next iterate, not merely in hidden
normalizing data. -/
theorem primitive_C_valuation_growth217 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) {p : ℕ}
    (hp : p.Prime) (hd : 1 ≤ D.factorization p)
    (hDef : D.factorization p+2 ≤ C.factorization p) :
    1 ≤ x.factorization p ∧ 2*x.factorization p+1 ≤ (g x).factorization p := by
  have hC : 0 < C := by omega
  have hPC1 : p^1∣C := (hp.pow_dvd_iff_le_factorization hC.ne').mpr (by omega)
  have hPC : p∣C := by simpa using hPC1
  have hAC : A.Coprime C := by rw [←hABC,add_comm];exact Nat.coprime_add_self_right.mpr hcop
  have hBC : B.Coprime C := by rw [←hABC];exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPA : ¬p∣A := by
    intro H
    have J := Nat.dvd_gcd H hPC
    rw [hAC.gcd_eq_one] at J
    exact hp.not_dvd_one J
  have hPB : ¬p∣B := by
    intro H
    have J := Nat.dvd_gcd H hPC
    rw [hBC.gcd_eq_one] at J
    exact hp.not_dvd_one J
  have he := congrArg (fun N : ℕ=>N.factorization p) hM
  rw [Nat.factorization_pow,Nat.factorization_mul hD.ne' hC.ne'] at he
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at he
  rw [hG,hX,Nat.factorization_mul hD.ne' hA.ne',
    Nat.factorization_mul hm.ne' (mul_ne_zero hD.ne' hB.ne'),
    Nat.factorization_mul hD.ne' hB.ne']
  simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hPA,
    Nat.factorization_eq_zero_of_not_dvd hPB,add_zero]
  omega

/-- A more-than-doubling prime cannot arise while every other prime
valuation is nondecreasing: that would force p²*x|g(x), contrary
to the universal growth cap. Thus nonterminal no-new steps transfer
prime-power mass between at least two distinct primes. -/
theorem valuation_redistribution217 {x p : ℕ}
    (hx : 0 < x) (hg : 0 < g x) (hp : p.Prime)
    (hpx : 1 ≤ x.factorization p)
    (hGrow : 2*x.factorization p+1 ≤ (g x).factorization p) :
    ∃ q : ℕ,q.Prime ∧ q ≠ p ∧ (g x).factorization q < x.factorization q := by
  have hd : ¬x∣g x := by
    intro H
    have Hval := (Nat.factorization_le_iff_dvd hx.ne' hg.ne').mpr H
    have hP2 : p^2*x ∣ g x := by
      apply (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hx.ne') hg.ne').mp
      intro q
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hx.ne',Nat.factorization_pow]
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      by_cases E : q=p
      · subst q
        simp only [hp.factorization,Finsupp.single_eq_same,mul_one]
        omega
      · simpa [hp.factorization,E,Ne.symm E] using Hval q
    have hLower := Nat.le_of_dvd hg hP2
    have h4 : 4 ≤ p^2 := Nat.pow_le_pow_left hp.two_le 2
    have H4 := Nat.mul_le_mul_right x h4
    have Hcap := growth_cap210 x
    omega
  rw [←Nat.factorization_le_iff_dvd hx.ne' hg.ne'] at hd
  change ¬∀ q : ℕ,x.factorization q ≤ (g x).factorization q at hd
  push Not at hd
  obtain ⟨q,hq⟩:=hd
  have hPrime : q.Prime := by
    by_contra H
    have H0 : x.factorization q=0 := Nat.factorization_eq_zero_of_not_prime _ H
    omega
  have hneq : q ≠ p := by
    intro E
    subst q
    omega
  exact ⟨q,hPrime,hneq,hq⟩



private def RadicalTransport214 (n : ℕ) : Prop :=
  ∀ t : ℕ, let x:=g^[t] n
    let m:=csqrt x
    let b:=m^2-x
    (NoNewPrime212 x → 2*b ≤ m → g (g x) < x) ∧
    (∀ p e : ℕ, p.Prime → m=UniqueFactorizationMonoid.radical m*p^e →
      (∀ q : ℕ, q.Prime → q∣m → q ≠ p → 2*p^e ≤ q) →
      NoNewPrime212 x → g (g x) < x) ∧
    (∀ D A B C : ℕ, 0 < D → 0 < A → 0 < B → A.Coprime B →
      A+B=C → x=D*A → m^2=D*C → b=D*B →
      (∀ p : ℕ,p.Prime → A.factorization p ≤ 2) → ¬SamePrimeSupport212 x) ∧
    (∀ D A B C : ℕ, 0 < D → 0 < A → 0 < B → A.Coprime B →
      A+B=C → x=D*A → m^2=D*C → b=D*B → NoNewPrime212 x →
      ∃ p : ℕ,p.Prime ∧ 1 ≤ D.factorization p ∧ D.factorization p+2 ≤ C.factorization p ∧
        (C.factorization p-D.factorization p)%2=0 ∧ p^3∣C ∧
        1 ≤ x.factorization p ∧ 2*x.factorization p+1 ≤ (g x).factorization p ∧
        ∃ q : ℕ,q.Prime ∧ q ≠ p ∧ (g x).factorization q < x.factorization q)

private theorem injective_radical_transport214 {n : ℕ}
    (hinj : Function.Injective (fun t:ℕ=> g^[t] n)) : RadicalTransport214 n := by
  have hPos (t : ℕ) : 0 < g^[t] n := by
    by_contra! h
    have E : g^[t] n=0 := by omega
    have E' : g^[t+1] n=0 := by rw [Function.iterate_succ_apply',E,g_zero]
    have K:=hinj (E.trans E'.symm)
    omega
  intro t
  dsimp only
  let x:=g^[t] n
  let m:=csqrt x
  let b:=m^2-x
  have hx : 0 < x := hPos t
  have hhi : x ≤ m^2 := (csqrt_bounds x).1
  have hlo : (m-1)^2 < x := (csqrt_bounds x).2 hx
  have hm : 0 < m := by
    by_contra! H
    have E : m=0 := by omega
    rw [E] at hhi
    omega
  have hG : g x=m*b := rfl
  have hg : 0 < g x := by simpa [x,Function.iterate_succ_apply'] using hPos (t+1)
  have hgg : 0 < g (g x) := by
    simpa [x,show t+2=(t+1)+1 by omega,Function.iterate_succ_apply'] using hPos (t+2)
  have hb : 0 < b := by
    by_contra! H
    have E : b=0 := by omega
    rw [hG,E,mul_zero] at hg
    omega
  have hSum : x+b=m^2 := by dsimp [b];omega
  have E : m^2=(m-1)^2+(2*m-1) := by
    zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hCap : b ≤ 2*m-2 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro hNo hHalf
    exact no_new_half_return214 hm hb hHalf hSum hG hNo
  · intro p e hp hM hOther hNo
    exact sparse_repeated_root214 hm hb hCap hSum hG hp hM hOther hNo
  · intro D A B C hD hA hB hcop hABC hX hM hBB hCub hSame
    change x=D*A at hX
    change m^2=D*C at hM
    change b=D*B at hBB
    change SamePrimeSupport212 x at hSame
    have hg' : g x=m*(D*B) := by rw [hG,hBB]
    have hCap' : D*B ≤ 2*m-2 := by rwa [←hBB]
    have H := (primitive_A_cubefree214 hm hD hA hB hcop hABC hX hM hg' hCap' hSame ((cubefree_radical_square214 A hA).mp hCub)).2
    exact (Nat.ne_of_gt hgg) H
  · intro D A B C hD hA hB hcop hABC hX hM hBB hNo
    change x=D*A at hX
    change m^2=D*C at hM
    change b=D*B at hBB
    change NoNewPrime212 x at hNo
    have hg' : g x=m*(D*B) := by rw [hG,hBB]
    have hCap' : D*B ≤ 2*m-2 := by rwa [←hBB]
    obtain ⟨p,hp,hd,hDef,hParity,hCube⟩ :=
      primitive_C_cube_witness217 hm hD hA hB hcop hABC hX hM hg' hCap' hNo hgg.ne'
    obtain ⟨hxp,hGrow⟩ :=
      primitive_C_valuation_growth217 hm hD hA hB hcop hABC hX hM hg' hp hd hDef
    exact ⟨p,hp,hd,hDef,hParity,hCube,hxp,hGrow,valuation_redistribution217 hx hg hp hxp hGrow⟩


/-- The primitive triple admits an exact radical criterion: all primes
of B and C must divide the normalization D, and this condition is
sufficient, not merely necessary. Equal support requires A as well. -/
private theorem radical_criterion220 {N D : ℕ} (hN : 0 < N) (hD : 0 < D) :
    UniqueFactorizationMonoid.radical N ∣ D ↔
      ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D := by
  rw [Nat.radical_dvd_iff hD.ne']
  constructor
  · intro H p hp hd
    exact (Nat.mem_primeFactors.mp (H (Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩))).2.1
  · intro H p hp
    obtain ⟨hP,hV,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP,H p hP hV,hD.ne'⟩

theorem primitive_support_exact220 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) :
    (NoNewPrime212 x ↔ UniqueFactorizationMonoid.radical (B*C) ∣ D) ∧
    (SamePrimeSupport212 x ↔ UniqueFactorizationMonoid.radical (A*(B*C)) ∣ D) := by
  have hC : 0 < C := by omega
  have hAC : A.Coprime C := by rw [←hABC,add_comm];exact Nat.coprime_add_self_right.mpr hcop
  have hSum : x+D*B=m^2 := by rw [hX,←Nat.mul_add,hABC,hM]
  have hBCpos : 0 < B*C := Nat.mul_pos hB hC
  have hABCpos : 0 < A*(B*C) := Nat.mul_pos hA hBCpos
  have noNew : NoNewPrime212 x ↔ UniqueFactorizationMonoid.radical (B*C) ∣ D := by
    rw [radical_criterion220 hBCpos hD]
    constructor
    · intro H p hp hP
      have hY : p∣g x := by
        rw [hG]
        rcases hp.dvd_mul.mp hP with hPB|hPC
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hPB _) _
        · have hPm : p∣m := hp.dvd_of_dvd_pow (hM.symm ▸ dvd_mul_of_dvd_right hPC D)
          exact dvd_mul_of_dvd_left hPm _
      have hPA : ¬p∣A := by
        intro hPA
        rcases hp.dvd_mul.mp hP with hPB|hPC
        · have H := Nat.dvd_gcd hPA hPB
          rw [hcop.gcd_eq_one] at H
          exact hp.not_dvd_one H
        · have H := Nat.dvd_gcd hPA hPC
          rw [hAC.gcd_eq_one] at H
          exact hp.not_dvd_one H
      have hPX := H p hp hY
      rw [hX] at hPX
      exact (hp.dvd_mul.mp hPX).resolve_right hPA
    · intro H p hp hY
      rw [hG] at hY
      have hPD : p∣D := by
        rcases hp.dvd_mul.mp hY with hPM|hPDB
        · have hPS : p∣D*C := by rw [←hM];exact hPM.trans (dvd_pow_self _ (by decide))
          rcases hp.dvd_mul.mp hPS with hPD|hPC
          · exact hPD
          · exact H p hp (dvd_mul_of_dvd_right hPC _)
        · rcases hp.dvd_mul.mp hPDB with hPD|hPB
          · exact hPD
          · exact H p hp (dvd_mul_of_dvd_left hPB _)
      rw [hX]
      exact dvd_mul_of_dvd_left hPD _
  refine ⟨noNew,?_⟩
  rw [radical_criterion220 hABCpos hD]
  constructor
  · intro H p hp hP
    rcases hp.dvd_mul.mp hP with hPA|hPBC
    · have hPX : p∣x := by rw [hX];exact dvd_mul_of_dvd_right hPA _
      have hPY := (H p hp).mpr hPX
      have hPB := ((prime_flow212 hSum hG hp).1.mp ⟨hPY,hPX⟩).2
      rcases hp.dvd_mul.mp hPB with hPD|hPB
      · exact hPD
      · have K := Nat.dvd_gcd hPA hPB
        rw [hcop.gcd_eq_one] at K
        exact False.elim (hp.not_dvd_one K)
    · have hR := noNew.mp (fun p hp h => (H p hp).mp h)
      exact (radical_criterion220 hBCpos hD).mp hR p hp hPBC
  · intro H p hp
    have Hno : NoNewPrime212 x := noNew.mpr ((radical_criterion220 hBCpos hD).mpr
      (fun q hq h => H q hq (dvd_mul_of_dvd_right h _)))
    refine ⟨Hno p hp,?_⟩
    intro hPX
    rw [hX] at hPX
    rw [hG]
    have hPD : p∣D := by
      rcases hp.dvd_mul.mp hPX with hPD|hPA
      · exact hPD
      · exact H p hp (dvd_mul_of_dvd_left hPA _)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPD _) _

/-- Unique squarefree decomposition of the denominator fixes the
entire quadratic dependence of the normalization on one scale t. -/
theorem squarefree_scale220 {m D C s c : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hs : 0 < s) (hc : 0 < c)
    (hSf : Squarefree s) (hC : C=c^2*s) (hM : m^2=D*C) :
    ∃ t : ℕ, 0 < t ∧ m=s*c*t ∧ D=s*t^2 := by
  have hCC : 0 < C := by rw [hC];positivity
  have hDiv : s*c∣m := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hs.ne' hc.ne') hm.ne').mp
    intro p
    have E := congrArg (fun N : ℕ => N.factorization p) hM
    rw [Nat.factorization_pow,Nat.factorization_mul hD.ne' hCC.ne',
      hC,Nat.factorization_mul (pow_ne_zero _ hc.ne') hs.ne',Nat.factorization_pow] at E
    rw [Nat.factorization_mul hs.ne' hc.ne']
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at E ⊢
    have h1 := (Nat.squarefree_iff_factorization_le_one hs.ne').mp hSf p
    omega
  obtain ⟨t,ht⟩:=hDiv
  have htpos : 0 < t := by
    by_contra! h
    have h0 : t=0 := by omega
    rw [h0,mul_zero] at ht
    omega
  have E : D*C=(s*t^2)*C := by
    rw [←hM,ht,hC]
    ring
  exact ⟨t,htpos,ht,Nat.eq_of_mul_eq_mul_right hCC E⟩

/-- If s is a squarefree divisor of N, the radical of N equals
s*r. For scales with D=s*t² its divisibility into D is exactly r|t. -/
theorem squarefree_radical_scale220 {N s : ℕ}
    (hN : 0 < N) (hs : 0 < s) (hSf : Squarefree s) (hDiv : s∣N) :
    ∃ r : ℕ, 0 < r ∧ UniqueFactorizationMonoid.radical N=s*r ∧
      ∀ t : ℕ, UniqueFactorizationMonoid.radical N ∣ s*t^2 ↔ r∣t := by
  have H := (UniqueFactorizationMonoid.dvd_radical_iff hSf.isRadical hN.ne').mpr hDiv
  obtain ⟨r,hr⟩:=H
  have hrpos : 0 < r := by
    by_contra! H0
    have E : r=0 := by omega
    rw [E,mul_zero] at hr
    exact UniqueFactorizationMonoid.radical_ne_zero hr
  refine ⟨r,hrpos,hr,fun t => ⟨?_,?_⟩⟩
  · intro H
    have H' : UniqueFactorizationMonoid.radical N∣(s*t)^2 := by
      apply H.trans
      refine ⟨s,?_⟩
      ring
    have H'' := (UniqueFactorizationMonoid.squarefree_radical.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp H'
    rw [hr] at H''
    exact (Nat.mul_dvd_mul_iff_left hs).mp H''
  · intro H
    rw [hr]
    exact mul_dvd_mul_left s (H.trans (dvd_pow_self _ (by decide)))

/-- Complete scale parameterization for any positive primitive triple.
The two support requirements are simple divisibility by explicit
radical quotients. The shell imposes t*B<2*c, so all admissible scales
of the triple lie in a known finite arithmetic progression. -/
theorem primitive_scale_exact220 {x m D A B C : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hABC : A+B=C) (hX : x=D*A)
    (hM : m^2=D*C) (hG : g x=m*(D*B)) (hCap : D*B ≤ 2*m-2) :
    ∃ s c t r R : ℕ, 0 < s ∧ 0 < c ∧ 0 < t ∧ 0 < r ∧ 0 < R ∧
      Squarefree s ∧ C=c^2*s ∧ m=s*c*t ∧ D=s*t^2 ∧
      UniqueFactorizationMonoid.radical (B*C)=s*r ∧
      UniqueFactorizationMonoid.radical (A*(B*C))=s*R ∧
      t*B < 2*c ∧
      (NoNewPrime212 x ↔ r∣t) ∧ (SamePrimeSupport212 x ↔ R∣t) := by
  have hC : 0 < C := by omega
  obtain ⟨s,c,hs,hc,hSC,hSf⟩:=Nat.sq_mul_squarefree_of_pos hC
  have hSC' : C=c^2*s := hSC.symm
  obtain ⟨t,ht,hmt,hdt⟩:=squarefree_scale220 hm hD hs hc hSf hSC' hM
  have hSD : s∣C := by rw [hSC'];exact dvd_mul_left _ _
  have hBCpos := Nat.mul_pos hB hC
  have hABCpos := Nat.mul_pos hA hBCpos
  obtain ⟨r,hr,hRad,hEq⟩:=squarefree_radical_scale220 hBCpos hs hSf
    (hSD.trans (dvd_mul_left _ _))
  obtain ⟨R,hR,hRadR,hEqR⟩:=squarefree_radical_scale220 hABCpos hs hSf
    (hSD.trans ((dvd_mul_left C B).trans (dvd_mul_left (B*C) A)))
  have hT : t*B < 2*c := by
    by_contra! H
    have J := Nat.mul_le_mul_left (s*t) H
    have E : (s*t)*(t*B)=D*B := by rw [hdt];ring
    have F : (s*t)*(2*c)=2*m := by rw [hmt];ring
    rw [E,F] at J
    omega
  have hExact := primitive_support_exact220 hm hD hA hB hcop hABC hX hM hG
  refine ⟨s,c,t,r,R,hs,hc,ht,hr,hR,hSf,hSC',hmt,hdt,hRad,hRadR,hT,?_,?_⟩
  · rw [hExact.1,hdt,hEq]
  · rw [hExact.2,hdt,hEqR]


/-- The arithmetic progression of candidate scales is exact:
whenever the radical quotient divides t, the strict shell inequality
alone suffices. There is no missing small-scale exception, since
the radical of B*C is at least two. -/
theorem primitive_scale_lift220 {A B C s c r R t : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) (hABC : A+B=C)
    (hs : 0 < s) (hc : 0 < c) (hSf : Squarefree s) (hC : C=c^2*s)
    (hr : 0 < r) (hR : 0 < R) (ht : 0 < t)
    (hRad : UniqueFactorizationMonoid.radical (B*C)=s*r)
    (hRadR : UniqueFactorizationMonoid.radical (A*(B*C))=s*R) :
    let D:=s*t^2
    let m:=s*c*t
    let x:=D*A
    ((D*B ≤ 2*m-2 ∧ NoNewPrime212 x) ↔ r∣t ∧ t*B < 2*c) ∧
    ((D*B ≤ 2*m-2 ∧ SamePrimeSupport212 x) ↔ R∣t ∧ t*B < 2*c) := by
  dsimp only
  let D:=s*t^2
  let m:=s*c*t
  let x:=D*A
  change ((D*B ≤ 2*m-2 ∧ NoNewPrime212 x) ↔ r∣t ∧ t*B < 2*c) ∧
    ((D*B ≤ 2*m-2 ∧ SamePrimeSupport212 x) ↔ R∣t ∧ t*B < 2*c)
  have hD : 0 < D := by dsimp [D];positivity
  have hm : 0 < m := by dsimp [m];positivity
  have hCpos : 0 < C := by omega
  have hM : m^2=D*C := by dsimp [m,D];rw [hC];ring
  have hSD : s∣C := by rw [hC];exact dvd_mul_left _ _
  have hBCpos := Nat.mul_pos hB hCpos
  have hABCpos := Nat.mul_pos hA hBCpos
  obtain ⟨r',_,hr',hEq⟩:=squarefree_radical_scale220 hBCpos hs hSf
    (hSD.trans (dvd_mul_left _ _))
  obtain ⟨R',_,hR',hEqR⟩:=squarefree_radical_scale220 hABCpos hs hSf
    (hSD.trans ((dvd_mul_left C B).trans (dvd_mul_left (B*C) A)))
  have Er : r'=r := Nat.eq_of_mul_eq_mul_left hs (hr'.symm.trans hRad)
  have ER : R'=R := Nat.eq_of_mul_eq_mul_left hs (hR'.symm.trans hRadR)
  subst r'
  subst R'
  have ET : (s*t)*(t*B)=D*B := by dsimp [D];ring
  have EM : (s*t)*(2*c)=2*m := by dsimp [m];ring
  have shellForward : D*B ≤ 2*m-2 → t*B < 2*c := by
    intro H
    by_contra! h
    have J := Nat.mul_le_mul_left (s*t) h
    rw [ET,EM] at J
    omega
  have shellBackward : 2 ≤ s*t → t*B < 2*c → D*B ≤ 2*m-2 := by
    intro hST h
    have J := Nat.mul_le_mul_left (s*t) (show t*B+1 ≤ 2*c by omega)
    rw [Nat.mul_add,mul_one,ET,EM] at J
    omega
  have hc2 : 2 ≤ C := by omega
  have hBC2 : 2 ≤ B*C := by
    exact hc2.trans (by simpa using Nat.mul_le_mul_right C (show 1≤B by omega))
  have hr2 : 2 ≤ s*r := by
    rw [←hRad]
    exact Nat.two_le_radical_iff.mpr hBC2
  have hR2 : 2 ≤ s*R := by
    rw [←hRadR]
    have J := Nat.mul_le_mul_right (B*C) (show 1 ≤ A by omega)
    have K : B*C ≤ A*(B*C) := by simpa only [one_mul] using J
    exact Nat.two_le_radical_iff.mpr (hBC2.trans K)
  have support (hCap : D*B ≤ 2*m-2) :
      (NoNewPrime212 x ↔ r∣t) ∧ (SamePrimeSupport212 x ↔ R∣t) := by
    have hG := (primitive_lift204 hm hD hA hB hABC hM hCap).1
    have E := primitive_support_exact220 hm hD hA hB hcop hABC rfl hM hG
    exact ⟨E.1.trans (hEq t),E.2.trans (hEqR t)⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨hCap,hNo⟩
    exact ⟨(support hCap).1.mp hNo,shellForward hCap⟩
  · rintro ⟨hDiv,hLt⟩
    have H := Nat.mul_le_mul_left s (Nat.le_of_dvd ht hDiv)
    have hCap := shellBackward (hr2.trans H) hLt
    exact ⟨hCap,(support hCap).1.mpr hDiv⟩
  · rintro ⟨hCap,hSame⟩
    exact ⟨(support hCap).2.mp hSame,shellForward hCap⟩
  · rintro ⟨hDiv,hLt⟩
    have H := Nat.mul_le_mul_left s (Nat.le_of_dvd ht hDiv)
    have hCap := shellBackward (hR2.trans H) hLt
    exact ⟨hCap,(support hCap).2.mpr hDiv⟩

/-- Substituting t=r*k (or R*k) gives the exact closed interval of
positive scale indices. Thus the number of admissible scales for a
fixed primitive triple is floor((2*c-1)/(r*B)), respectively with R.
This is a statement about scales, not a count of all orbit states. -/
theorem scale_index_interval220 {c r B k : ℕ} (hr : 0 < r) (hB : 0 < B) :
    (r*k)*B < 2*c ↔ k ≤ (2*c-1)/(r*B) ∧ 0 < c := by
  have hRB := Nat.mul_pos hr hB
  constructor
  · intro H
    refine ⟨(Nat.le_div_iff_mul_le hRB).mpr ?_,by omega⟩
    have E : k*(r*B)=(r*k)*B := by ring
    rw [E]
    omega
  · rintro ⟨H,hc⟩
    have J := (Nat.le_div_iff_mul_le hRB).mp H
    have E : k*(r*B)=(r*k)*B := by ring
    rw [E] at J
    omega

private def ExactScale220 (n : ℕ) : Prop :=
  ∀ i D A B C : ℕ, let x:=g^[i] n
    let m:=csqrt x
    let b:=m^2-x
    0 < D → 0 < A → 0 < B → A.Coprime B → A+B=C →
    x=D*A → m^2=D*C → b=D*B →
    ∃ s c t r R : ℕ, 0 < s ∧ 0 < c ∧ 0 < t ∧ 0 < r ∧ 0 < R ∧
      Squarefree s ∧ C=c^2*s ∧ m=s*c*t ∧ D=s*t^2 ∧
      UniqueFactorizationMonoid.radical (B*C)=s*r ∧
      UniqueFactorizationMonoid.radical (A*(B*C))=s*R ∧
      t*B < 2*c ∧
      (NoNewPrime212 x ↔ r∣t) ∧ (SamePrimeSupport212 x ↔ R∣t)

private theorem injective_exact_scale220 {n : ℕ}
    (hinj : Function.Injective (fun i : ℕ=>g^[i] n)) : ExactScale220 n := by
  intro i D A B C
  dsimp only
  intro hD hA hB hcop hABC hX hM hb
  let x:=g^[i] n
  let m:=csqrt x
  have hx : 0 < x := by rw [show x=D*A from hX]; positivity
  have hhi : x ≤ m^2 := (csqrt_bounds x).1
  have hlo : (m-1)^2 < x := (csqrt_bounds x).2 hx
  have hm : 0 < m := by
    by_contra! H
    have E : m=0 := by omega
    rw [E] at hhi
    omega
  have hCap : D*B ≤ 2*m-2 := by
    have E : m^2=(m-1)^2+(2*m-1) := by
      zify [show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
      ring
    change m^2-x=D*B at hb
    omega
  have hG : g x=m*(D*B) := by
    change m*(m^2-x)=m*(D*B)
    rw [show m^2-x=D*B from hb]
  exact primitive_scale_exact220 hm hD hA hB hcop hABC hX hM hG hCap

private noncomputable def noNewSet226 (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (fun x => 0 < g x ∧ NoNewPrime212 x)

private noncomputable def noNewCount226 (N : ℕ) : ℕ := (noNewSet226 N).card

private theorem no_new_mem226 {N x : ℕ} :
    x∈noNewSet226 N ↔ x ≤ N ∧ 0 < g x ∧ NoNewPrime212 x := by
  classical
  simp [noNewSet226,Nat.lt_succ_iff]

private theorem no_new_mono226 {N M : ℕ} (h : N ≤ M) :
    noNewCount226 N ≤ noNewCount226 M := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hX,hg,hNo⟩:=no_new_mem226.mp hx
  exact no_new_mem226.mpr ⟨hX.trans h,hg,hNo⟩

private theorem shell_count_data226 {M x : ℕ}
    (hx : x ≤ M^2) (hg : 0 < g x) :
    let m:=csqrt x
    let b:=m^2-x
    0 < m ∧ 0 < b ∧ m ≤ M ∧ b ≤ 2*m ∧ x+b=m^2 ∧ g x=m*b := by
  dsimp only
  let m:=csqrt x
  let b:=m^2-x
  have hx0 : 0 < x := by
    by_contra! h
    have E:x=0:=by omega
    rw[E,g_zero] at hg
    omega
  have hHi:x ≤ m^2:=(csqrt_bounds x).1
  have hLo:(m-1)^2 < x:=(csqrt_bounds x).2 hx0
  have hG:g x=m*b:=rfl
  have hm:0 < m:=by
    by_contra! h
    have E:m=0:=by omega
    rw[E,zero_mul] at hG
    omega
  have hb:0 < b:=by
    by_contra! h
    have E:b=0:=by omega
    rw[E,mul_zero] at hG
    omega
  have hmM:m ≤ M:=by
    by_contra! H
    have I:=Nat.pow_le_pow_left (show M ≤ m-1 by omega) 2
    omega
  have hShell:m^2=(m-1)^2+(2*m-1):=by
    zify[show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
    ring
  have hB:b ≤ 2*m:=by dsimp[b];omega
  exact ⟨hm,hb,hmM,hB,Nat.add_sub_of_le hHi,hG⟩

/-- A root m=c²*s with s squarefree has radical at least s.
If its deficit b is a multiple of that radical, writing
b=rad(m)*v gives v ≤ 2*c². The two positive integers s,v can
therefore be packed into one integer j < 2*M when m ≤ M. -/
private noncomputable def decode226 (c j : ℕ) : ℕ :=
  let m:=c^2*(j/(2*c^2)+1)
  m^2-UniqueFactorizationMonoid.radical m*(j%(2*c^2)+1)

private noncomputable def codingBox226 (M T : ℕ) : Finset ℕ :=
  (Finset.range T ×ˢ Finset.range (2*M)).image
    (fun z=>decode226 (z.1+1) z.2)

private theorem coding_member226 {M T x : ℕ} (hT:M ≤ T^2)
    (hx:x ≤ M^2) (hg:0 < g x) (hNo:NoNewPrime212 x) :
    x∈codingBox226 M T := by
  obtain ⟨hm,hb,hmM,hcap,hSum,hG⟩:=shell_count_data226 hx hg
  let m:=csqrt x
  let b:=m^2-x
  let R:=UniqueFactorizationMonoid.radical m
  change 0 < m at hm
  change 0 < b at hb
  change m ≤ M at hmM
  change b ≤ 2*m at hcap
  change x+b=m^2 at hSum
  change g x=m*b at hG
  obtain ⟨s,c,hs,hc,hSC,hSf⟩:=Nat.sq_mul_squarefree_of_pos hm
  change c^2*s=m at hSC
  have hsD:s∣m:=by rw[←hSC];exact dvd_mul_left _ _
  have hsR: s∣R:=(UniqueFactorizationMonoid.dvd_radical_iff hSf.isRadical hm.ne').mpr hsD
  have hsLe:s ≤ R:=Nat.le_of_dvd (Nat.radical_pos m) hsR
  have hcM:c^2 ≤ m:=by
    rw[←hSC]
    simpa using Nat.mul_le_mul_left (c^2) (show 1 ≤ s by omega)
  have hcT:c ≤ T:=by
    by_contra! h
    have H:=Nat.pow_lt_pow_left h (by decide : 2≠0)
    have I:=hcM.trans (hmM.trans hT)
    omega
  have hD:R∣b:=no_new_radical212 hb hSum hG hNo
  obtain ⟨v,hbd⟩:=hD
  have hv:0 < v:=by
    by_contra! H
    have E:v=0:=by omega
    rw[E,mul_zero] at hbd
    omega
  let w:=2*c^2
  have hw:0 < w:=by dsimp[w];positivity
  have hvw:v ≤ w:=by
    apply Nat.le_of_mul_le_mul_left _ hs
    calc
      s*v ≤ R*v:=Nat.mul_le_mul_right v hsLe
      _=b:=hbd.symm
      _ ≤ 2*m:=hcap
      _=s*w:=by rw[←hSC];dsimp[w];ring
  have hvlt:v-1 < w:=by omega
  let j:=(s-1)*w+(v-1)
  have hj: j < 2*M:=by
    calc
      j < (s-1)*w+w:=Nat.add_lt_add_left hvlt _
      _=(s-1+1)*w:=by ring
      _=s*w:=by rw[Nat.sub_add_cancel (show 1 ≤ s by omega)]
      _=2*m:=by rw[←hSC];dsimp[w];ring
      _ ≤ 2*M:=Nat.mul_le_mul_left 2 hmM
  have hJdiv:j/w=s-1:=by
    dsimp[j]
    rw[show (s-1)*w+(v-1)=w*(s-1)+(v-1) by ring,
      Nat.mul_add_div hw,Nat.div_eq_of_lt hvlt,add_zero]
  have hJmod:j%w=v-1:=Nat.mul_add_mod_of_lt hvlt
  apply Finset.mem_image.mpr
  refine ⟨(c-1,j),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hj⟩,?_⟩
  change decode226 (c-1+1) j=x
  rw[Nat.sub_add_cancel (show 1 ≤ c by omega),decode226]
  change (c^2*(j/w+1))^2-
    UniqueFactorizationMonoid.radical (c^2*(j/w+1))*(j%w+1)=x
  rw[hJdiv,hJmod,Nat.sub_add_cancel (show 1 ≤ s by omega),
    Nat.sub_add_cancel (show 1 ≤ v by omega),hSC]
  change m^2-R*v=x
  rw[←hbd]
  omega

/-- Uniform explicit count: at most 2*M*T no-new-prime positive
steps start below M² whenever M ≤ T². The entire argument is by
a finite coding rectangle, not enumeration at a fixed cutoff. -/
theorem no_new_count_generic226 (M T : ℕ) (hT:M ≤ T^2) :
    noNewCount226 (M^2) ≤ 2*M*T := by
  classical
  calc
    noNewCount226 (M^2) ≤ (codingBox226 M T).card:=by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hX,hg,hNo⟩:=no_new_mem226.mp hx
      exact coding_member226 hT hX hg hNo
    _ ≤ (Finset.range T ×ˢ Finset.range (2*M)).card:=Finset.card_image_le
    _=2*M*T:=by rw[Finset.card_product,Finset.card_range,Finset.card_range];ring

/-- The state-space count at fourth-power height grows at most
cubically. In particular this is a genuine sublinear bound. -/
theorem no_new_count_power226 (k : ℕ) :
    noNewCount226 (k^4) ≤ 2*k^3 := by
  have H:=no_new_count_generic226 (k^2) k le_rfl
  calc
    _=noNewCount226 ((k^2)^2):=by rw[show (k^2)^2=k^4 by ring]
    _ ≤ 2*k^2*k:=H
    _=2*k^3:=by ring

/-- For every positive integer q, all sufficiently large N satisfy
q*count(N) ≤ N. This elementary density-zero conclusion is over
starting integers, not over time along a particular orbit. -/
theorem no_new_density226 (q : ℕ) (hq:0 < q) :
    ∃ N0 : ℕ, ∀ N ≥ N0, q*noNewCount226 N ≤ N := by
  let B:=16*q+1
  refine ⟨B^4,?_⟩
  intro N hN
  have hex : ∃ t:ℕ,N < t^4:=by
    refine ⟨N+1,?_⟩
    have H:=Nat.pow_le_pow_right (show 0 < N+1 by omega) (show 1 ≤ 4 by decide)
    rw[pow_one] at H
    omega
  let t:=Nat.find hex
  have ht:N < t^4:=Nat.find_spec hex
  have ht0:0 < t:=by
    by_contra! H
    have E:t=0:=by omega
    rw[E] at ht
    norm_num at ht
  let k:=t-1
  have htk:k+1=t:=by dsimp[k];omega
  have hLo:k^4 ≤ N:=by
    by_contra! H
    have I:=Nat.find_min' hex H
    change t ≤ k at I
    omega
  have hBk:B ≤ k:=by
    by_contra! H
    have J:=Nat.pow_le_pow_left (show t ≤ B by omega) 4
    exact (not_lt_of_ge (J.trans hN)) ht
  have hk:0 < k:=by dsimp[B] at hBk;omega
  have hHi:N ≤ (k+1)^4:=by rw[htk];exact ht.le
  have C:=no_new_count_power226 (k+1)
  have hK:16*q ≤ k:=by dsimp[B] at hBk;omega
  calc
    q*noNewCount226 N ≤ q*noNewCount226 ((k+1)^4):=
      Nat.mul_le_mul_left _ (no_new_mono226 hHi)
    _ ≤ q*(2*(k+1)^3):=Nat.mul_le_mul_left _ C
    _ ≤ q*(2*(2*k)^3):=Nat.mul_le_mul_left q
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3))
    _=(16*q)*k^3:=by ring
    _ ≤ k*k^3:=Nat.mul_le_mul_right _ hK
    _=k^4:=by ring
    _ ≤ N:=hLo

private noncomputable def visitSet226 (n N k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter (fun i =>
    g^[i] n ≤ N ∧ 0 < g (g^[i] n) ∧ NoNewPrime212 (g^[i] n))

private def OrbitScarcity226 (n : ℕ) : Prop :=
  ∀ N k, (visitSet226 n N k).card ≤ noNewCount226 N

/-- The state-space sparsity bound transfers to the number of
distinct visits below a prescribed height in any injective orbit. -/
theorem injective_orbit_scarcity226 {n : ℕ}
    (hinj : Function.Injective (fun i:ℕ=>g^[i] n)) : OrbitScarcity226 n := by
  classical
  intro N k
  apply Finset.card_le_card_of_injOn (fun i=>g^[i] n)
  · intro i hi
    have H := (Finset.mem_filter.mp hi).2
    exact no_new_mem226.mpr H
  · exact hinj.injOn



private def powerPairs230 (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun z=>0 < z.1 ∧ 0 < z.2 ∧ z.1^2*z.2^3 ≤ N)

private theorem pair_mem230 {N a b : ℕ} :
    (a,b)∈powerPairs230 N ↔ 0 < a ∧ 0 < b ∧ a^2*b^3 ≤ N := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨ha,hb,hP⟩
    have ha2:a ≤ a^2:=by
      simpa only[pow_one] using Nat.pow_le_pow_right ha (by decide : 1 ≤ 2)
    have hb3:b ≤ b^3:=by
      simpa only[pow_one] using Nat.pow_le_pow_right hb (by decide : 1 ≤ 3)
    have hB3 : 1 ≤ b^3 := Nat.succ_le_of_lt (pow_pos hb _)
    have hA2 : 1 ≤ a^2 := Nat.succ_le_of_lt (pow_pos ha _)
    have hAA : a^2 ≤ a^2*b^3 := by
      simpa only[mul_one] using Nat.mul_le_mul_left (a^2) hB3
    have hBB : b^3 ≤ a^2*b^3 := by
      simpa only[one_mul] using Nat.mul_le_mul_right (b^3) hA2
    have haN : a ≤ N := ha2.trans (hAA.trans hP)
    have hbN : b ≤ N := hb3.trans (hBB.trans hP)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,ha,hb,hP⟩

private theorem pair_small230 (N : ℕ) :
    ((powerPairs230 N).filter (fun z=>z.2 < 4)).card ≤ 3*Nat.sqrt N := by
  classical
  calc
    _ ≤ ((Finset.range (Nat.sqrt N)) ×ˢ (Finset.range 3)).card := by
      apply Finset.card_le_card_of_injOn (fun z:ℕ×ℕ => (z.1-1,z.2-1))
      · rintro ⟨a,b⟩ hz
        obtain ⟨hZ,hb4⟩:=Finset.mem_filter.mp hz
        obtain ⟨ha,hb,hP⟩:=pair_mem230.mp hZ
        have haSq:a^2 ≤ N:=by
          have H:=Nat.mul_le_mul_left (a^2) (Nat.succ_le_of_lt (pow_pos hb 3))
          change a^2 * 1 ≤ a^2*b^3 at H
          rw[mul_one] at H
          exact H.trans hP
        have hAs:=Nat.le_sqrt'.mpr haSq
        change (a-1,b-1) ∈ Finset.range (Nat.sqrt N) ×ˢ Finset.range 3
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      · rintro ⟨a,b⟩ hA ⟨c,d⟩ hC hEq
        obtain ⟨ha,hb,_⟩:=pair_mem230.mp (Finset.mem_filter.mp hA).1
        obtain ⟨hc,hd,_⟩:=pair_mem230.mp (Finset.mem_filter.mp hC).1
        simp only [Prod.mk.injEq] at hEq ⊢
        exact ⟨by omega,by omega⟩
    _=3*Nat.sqrt N:=by simp [Finset.card_product,mul_comm]

private theorem pair_large230 (N : ℕ) :
    ((powerPairs230 N).filter (fun z=> ¬ z.2 < 4)).card ≤
      4*(powerPairs230 (N/64)).card := by
  classical
  calc
    _ ≤ ((powerPairs230 (N/64)) ×ˢ (Finset.range 4)).card := by
      apply Finset.card_le_card_of_injOn (fun z:ℕ×ℕ => ((z.1,z.2/4),z.2%4))
      · rintro ⟨a,b⟩ hz
        obtain ⟨hZ,hb4⟩:=Finset.mem_filter.mp hz
        obtain ⟨ha,hb,hP⟩:=pair_mem230.mp hZ
        have hB : 4*(b/4) ≤ b := by omega
        have H:=Nat.mul_le_mul_left (a^2) (Nat.pow_le_pow_left hB 3)
        have E:a^2*(4*(b/4))^3 = 64*(a^2*(b/4)^3):=by ring
        rw[E] at H
        have K := H.trans hP
        have hDiv : a^2*(b/4)^3 ≤ N/64 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
          omega
        change ((a,b/4),b%4) ∈ powerPairs230 (N/64) ×ˢ Finset.range 4
        exact Finset.mem_product.mpr ⟨pair_mem230.mpr ⟨ha,by omega,hDiv⟩,
          Finset.mem_range.mpr (by omega)⟩
      · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ hEq
        simp only [Prod.mk.injEq] at hEq ⊢
        exact ⟨hEq.1.1,by omega⟩
    _=4*(powerPairs230 (N/64)).card:=by simp [Finset.card_product,mul_comm]

private theorem square_root_scale230 (N:ℕ) : 8*Nat.sqrt (N/64) ≤ Nat.sqrt N := by
  apply Nat.le_sqrt'.mpr
  rw [show (8*Nat.sqrt (N/64))^2=64*(Nat.sqrt (N/64))^2 by ring]
  have H:=Nat.mul_le_mul_left 64 (Nat.sqrt_le' (N/64))
  exact H.trans (by omega)

theorem power_pairs_count230 (N:ℕ) : (powerPairs230 N).card ≤ 6*Nat.sqrt N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N=0
    · subst N
      simp [powerPairs230]
    · have hDiv:N/64 < N:=by omega
      have hSmall:=pair_small230 N
      have hLarge:=pair_large230 N
      have hI:=ih (N/64) hDiv
      have hS:=square_root_scale230 N
      have hPartition: ((powerPairs230 N).filter (fun z=>z.2 < 4)).card +
          ((powerPairs230 N).filter (fun z=> ¬ z.2 < 4)).card = (powerPairs230 N).card :=
        Finset.card_filter_add_card_filter_not (s:=powerPairs230 N) _
      omega

private def powerful230 (x:ℕ) : Prop := 0 < x ∧ ∀ p:ℕ,p.Prime → p∣x → p^2∣x

private theorem powerful_cube_square230 {x:ℕ} (h:powerful230 x) :
    ∃ a b:ℕ,0 < a ∧ 0 < b ∧ x=a^2*b^3 := by
  obtain ⟨s,c,hs,hc,hSC,hSf⟩:=Nat.sq_mul_squarefree_of_pos h.1
  have hsC : s∣c := by
    have H: UniqueFactorizationMonoid.radical s ∣ c := by
      apply (Nat.radical_dvd_iff hc.ne').mpr
      intro p hp
      obtain ⟨hP,hPS,_⟩:=Nat.mem_primeFactors.mp hp
      have hPX : p∣x:=by rw[←hSC];exact dvd_mul_of_dvd_right hPS _
      have hPD:p^2∣x:=h.2 p hP hPX
      have hPC:p∣c:=by
        by_contra hpC
        have hCoprime: (p^2).Coprime (c^2):=
          ((hP.coprime_iff_not_dvd.mpr hpC).pow_left 2).pow_right 2
        rw[←hSC] at hPD
        have E:=hCoprime.dvd_of_dvd_mul_left hPD
        exact (Nat.squarefree_iff_prime_squarefree.mp hSf p hP) (by simpa only[pow_two] using E)
      exact Nat.mem_primeFactors.mpr ⟨hP,hPC,hc.ne'⟩
    rw[Nat.radical_eq_prod_primeFactors,Nat.prod_primeFactors_of_squarefree hSf] at H
    exact H
  obtain ⟨a,hA⟩:=hsC
  refine ⟨a,s,by
    by_contra! h
    have E:a=0:=by omega
    rw[E,mul_zero] at hA
    omega,hs,?_⟩
  rw[←hSC,hA]
  ring

private noncomputable def powerfulSet230 (N:ℕ) : Finset ℕ :=
  (powerPairs230 N).image (fun z=>z.1^2*z.2^3)

private theorem powerful_mem230 {x N:ℕ} (hx:x ≤ N) (hp:powerful230 x) :
    x∈powerfulSet230 N := by
  obtain ⟨a,b,ha,hb,hEq⟩:=powerful_cube_square230 hp
  apply Finset.mem_image.mpr
  exact ⟨(a,b),pair_mem230.mpr ⟨ha,hb,hEq ▸ hx⟩,hEq.symm⟩

theorem powerful_set_count230 (N:ℕ) : (powerfulSet230 N).card ≤ 6*Nat.sqrt N :=
  Finset.card_image_le.trans (power_pairs_count230 N)

/-- A positive image with no new prime is powerful: each of its
prime divisors occurs in both factors of the image. -/
theorem no_new_powerful_image230 {x : ℕ} (hg : 0 < g x)
    (hNo : NoNewPrime212 x) : powerful230 (g x) := by
  obtain ⟨hm,hb,hmM,hcap,hSum,hG⟩:=shell_count_data226
    (M:=x+1) (show x ≤ (x+1)^2 by nlinarith) hg
  refine ⟨hg,?_⟩
  intro p hp hP
  rw [hG] at hP ⊢
  have H := (no_new_prime_iff212 hSum hG).mp hNo p hp
  rcases hp.dvd_mul.mp hP with hM|hB
  · rw[pow_two]
    exact mul_dvd_mul hM (H.mp hM)
  · rw[pow_two]
    exact mul_dvd_mul (H.mpr hB) hB

/-- The counting argument uses the one-to-one orbit of images,
not the number of possible predecessors of each image. The sharp
global growth cap puts those images below floor(12*N/5). -/
theorem orbit_no_new_root_bound230 {n : ℕ}
    (hinj : Function.Injective (fun i:ℕ=>g^[i] n)) (N k : ℕ) :
    (visitSet226 n N k).card ≤ 6*Nat.sqrt (12*N/5) := by
  classical
  calc
    _ ≤ (powerfulSet230 (12*N/5)).card := by
      apply Finset.card_le_card_of_injOn (fun i=>g^[i+1] n)
      · intro i hi
        have hI := (Finset.mem_filter.mp hi).2
        obtain ⟨hX,hg,hNo⟩:=hI
        have hB := (growth_cap210 (g^[i] n)).trans (Nat.mul_le_mul_left 12 hX)
        have hN : g (g^[i] n) ≤ 12*N/5 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0<5)).mpr
          omega
        change g^[i+1] n ∈ powerfulSet230 (12*N/5)
        rw[Function.iterate_succ_apply']
        exact powerful_mem230 hN (no_new_powerful_image230 hg hNo)
      · intro i _ j _ hE
        have H:=hinj hE
        omega
    _ ≤ 6*Nat.sqrt (12*N/5):=powerful_set_count230 _

/-- Any finite no-new-prime stretch contained below height N has
at most 6*sqrt(floor(12*N/5)) terms. In particular its maximal
starting-state height is at least quadratic in the stretch length.
No assertion about density in the time variable is made without a
height bound. -/
theorem no_new_stretch_height230 {n : ℕ}
    (hinj : Function.Injective (fun i:ℕ=>g^[i] n)) (N k : ℕ)
    (h : ∀ i < k, g^[i] n ≤ N ∧ 0 < g (g^[i] n) ∧ NoNewPrime212 (g^[i] n)) :
    k ≤ 6*Nat.sqrt (12*N/5) ∧ 5*k^2 ≤ 432*N := by
  have hSet : visitSet226 n N k = Finset.range k := by
    classical
    ext i
    simp only [visitSet226,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun H=>H.1,fun H=>⟨H,h i H⟩⟩
  have hB := orbit_no_new_root_bound230 hinj N k
  rw[hSet,Finset.card_range] at hB
  refine ⟨hB,?_⟩
  have H := Nat.pow_le_pow_left hB 2
  have hS := Nat.sqrt_le' (12*N/5)
  have E:(6*Nat.sqrt (12*N/5))^2 = 36*(Nat.sqrt (12*N/5))^2:=by ring
  rw[E] at H
  have J:=H.trans (Nat.mul_le_mul_left 36 hS)
  have K:=Nat.mul_le_mul_left 5 J
  omega

private def OrbitPowerful230 (n : ℕ) : Prop :=
  ∀ N k, (visitSet226 n N k).card ≤ 6*Nat.sqrt (12*N/5)


/-- A three-full integer has no prime divisor of valuation one or
two. The stronger class also forbids valuation exactly four. -/
private def fullThree236 (x:ℕ):Prop :=
  0 < x ∧ ∀ p:ℕ,p.Prime → p∣x → p^3∣x

private def fullNoFour236 (x:ℕ):Prop :=
  fullThree236 x ∧ ∀ p:ℕ,p.Prime → p^4∣x → p^5∣x

/-- At a positive no-new step whose input is powerful, every prime
of the ceiling root divides the deficit at least squared. -/
private theorem powerful_deficit236 {x m b:ℕ}
    (hPow:powerful230 x)(hSum:x+b=m^2)(hG:g x=m*b)
    (hNo:NoNewPrime212 x) :
    ∀ p:ℕ,p.Prime → p∣m → p^2∣b := by
  intro p hp hPm
  have hY:p∣g x:=by rw[hG];exact dvd_mul_of_dvd_left hPm _
  have hx2:=hPow.2 p hp (hNo p hp hY)
  have hm2:=pow_dvd_pow_of_dvd hPm 2
  rw[←hSum] at hm2
  exact (Nat.dvd_add_iff_right hx2).mpr hm2

/-- The second consecutive no-new image is three-full, not merely
powerful. Squares of root primes must divide the deficit. -/
theorem powerful_step_three236 {x:ℕ}
    (hPow:powerful230 x)(hg:0 < g x)(hNo:NoNewPrime212 x):
    fullThree236 (g x) := by
  obtain ⟨hm,hb,hmM,hcap,hSum,hG⟩:=shell_count_data226
    (M:=x+1) (show x≤(x+1)^2 by nlinarith) hg
  refine ⟨hg,?_⟩
  intro p hp hP
  rw[hG] at hP ⊢
  have hmP:p∣csqrt x:=by
    rcases hp.dvd_mul.mp hP with H|H
    · exact H
    · exact ((no_new_prime_iff212 hSum hG).mp hNo p hp).mpr H
  have hbP:=powerful_deficit236 hPow hSum hG hNo p hp hmP
  rw[show p^3=p*p^2 by ring]
  exact mul_dvd_mul hmP hbP

/-- A positive no-new step from a j-full source cannot survive
if its ceiling root has no prime of valuation at least j+1.
For each p^k dividing the root, k≤j gives p^k dividing both
the source and the squared root, hence the deficit. The root
divides the deficit, which must then equal the root. -/
theorem full_root_terminal236 {x:ℕ}(j:ℕ)
    (hx:0 < x)(hFull:∀ p:ℕ,p.Prime → p∣x → p^j∣x)
    (hg:0 < g x)(hNo:NoNewPrime212 x)
    (hCF:∀ p:ℕ,p.Prime → ¬p^(j+1)∣csqrt x) :
    g (g x)=0 := by
  obtain ⟨hm,hb,hmM,hcap,hSum,hG⟩:=shell_count_data226
    (M:=x+1) (show x≤(x+1)^2 by nlinarith) hg
  let m:=csqrt x
  let b:=m^2-x
  have hbD:m∣b:=by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd b m).mpr
    intro p k hp hPk
    by_cases hk:k=0
    · simp [hk]
    have hK:k≤j:=by
      by_contra! H
      exact hCF p hp ((Nat.pow_dvd_pow p (by omega:j+1≤k)).trans hPk)
    have hPM:p∣m:=by
      have H: p^1∣p^k:=Nat.pow_dvd_pow p (by omega)
      simpa only[pow_one] using H.trans hPk
    have hY:p∣g x:=by rw[hG];exact dvd_mul_of_dvd_left hPM _
    have hXk:p^k∣x:=(Nat.pow_dvd_pow p hK).trans (hFull p hp (hNo p hp hY))
    have hMk:p^k∣m^2:=by rw[pow_two];exact dvd_mul_of_dvd_left hPk _
    change x+b=m^2 at hSum
    rw[←hSum] at hMk
    exact (Nat.dvd_add_iff_right hXk).mpr hMk
  obtain ⟨t,ht⟩:=hbD
  have ht1:t=1:=by
    by_contra hh
    by_cases h0:t=0
    · simp[h0] at ht
      change 0 < b at hb
      omega
    · have hJ:2≤t:=by omega
      have H:=Nat.mul_le_mul_left m hJ
      change 0 < m at hm
      have hLo:(m-1)^2 < x:=(csqrt_bounds x).2 hx
      have hShell:m^2=(m-1)^2+(2*m-1):=by
        zify[show 1 ≤ m by omega,show 1 ≤ 2*m by omega]
        ring
      change x+b=m^2 at hSum
      omega
  have hEq:b=m:=by rw[ht,ht1,mul_one]
  change g x=m*b at hG
  rw[hG,hEq,←pow_two,g_sq]

/-- At a no-new step from a three-full source, valuation four
cannot occur in the image. If the root valuation is one, the
deficit valuation is exactly two; otherwise it is at least three. -/
theorem three_full_step_no_four236 {x:ℕ}
    (hFull:fullThree236 x)(hg:0 < g x)(hNo:NoNewPrime212 x):
    fullNoFour236 (g x) := by
  have hPow:powerful230 x:=⟨hFull.1,fun p hp hx=>
    (Nat.pow_dvd_pow p (by decide:2≤3)).trans (hFull.2 p hp hx)⟩
  refine ⟨powerful_step_three236 hPow hg hNo,?_⟩
  obtain ⟨hm,hb,hmM,hcap,hSum,hG⟩:=shell_count_data226
    (M:=x+1) (show x≤(x+1)^2 by nlinarith) hg
  let m:=csqrt x
  let b:=m^2-x
  intro p hp h4
  have hY:p∣g x:=by
    simpa only[pow_one] using (Nat.pow_dvd_pow p (by decide:1≤4)).trans h4
  have hx3:=hFull.2 p hp (hNo p hp hY)
  have hmP:p∣m:=by
    have H:=hY
    rw[hG] at H
    rcases hp.dvd_mul.mp H with H|H
    · exact H
    · exact ((no_new_prime_iff212 hSum hG).mp hNo p hp).mpr H
  have hm0:m≠0:=by change 0 < m at hm;omega
  have hb0:b≠0:=by change 0 < b at hb;omega
  have hm2:p^2∣m:=by
    by_contra hNot
    have hM1:1≤ m.factorization p:=(hp.dvd_iff_one_le_factorization hm0).mp hmP
    have hM2:¬2≤ m.factorization p:=fun H=>hNot ((hp.pow_dvd_iff_le_factorization hm0).mpr H)
    have hM:m.factorization p=1:=by omega
    have J:=h4
    change g x=m*b at hG
    rw[hG] at J
    have hL:4≤(m*b).factorization p:=(hp.pow_dvd_iff_le_factorization (mul_ne_zero hm0 hb0)).mp J
    rw[Nat.factorization_mul hm0 hb0,Finsupp.add_apply,hM] at hL
    have hb3:p^3∣b:=(hp.pow_dvd_iff_le_factorization hb0).mpr (by omega)
    have H := Nat.dvd_add hx3 hb3
    change x+b=m^2 at hSum
    rw[hSum] at H
    have hVal:3≤(m^2).factorization p:=(hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hm0)).mp H
    rw[Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hM] at hVal
    omega
  have hm3:p^3∣m^2:=by
    exact (Nat.pow_dvd_pow p (by decide:3≤4)).trans (by simpa only[←pow_mul] using pow_dvd_pow_of_dvd hm2 2)
  change x+b=m^2 at hSum
  rw[←hSum] at hm3
  have hb3:p^3∣b:=(Nat.dvd_add_iff_right hx3).mpr hm3
  change g x=m*b at hG
  rw[hG,show p^5=p^2*p^3 by ring]
  exact mul_dvd_mul hm2 hb3

/-- Assemble a multiplicative representation from the prime
factorization exponent representations; no uniqueness is required. -/
private theorem exponent_rep236 (e f x:ℕ) (hx:0 < x)
    (h:∀ p:ℕ,p.Prime → p∣x →
      ∃ i j k:ℕ,x.factorization p=3*i+e*j+f*k) :
    ∃ a b c:ℕ,0 < a ∧ 0 < b ∧ 0 < c ∧ x=a^3*b^e*c^f := by
  revert hx h
  induction x using Nat.recOnPrimeCoprime with
  | zero =>
    omega
  | prime_pow p n hp =>
    intro hx h
    by_cases hn:n=0
    · exact ⟨1,1,1,by decide,by decide,by decide,by simp[hn]⟩
    have hpD:p∣p^n:=dvd_pow_self p hn
    obtain ⟨i,j,k,hEq⟩:=h p hp hpD
    rw[Nat.factorization_pow_self hp] at hEq
    refine ⟨p^i,p^j,p^k,pow_pos hp.pos _,pow_pos hp.pos _,pow_pos hp.pos _,?_⟩
    rw[hEq,pow_add,pow_add,←pow_mul,←pow_mul,←pow_mul]
    rw[mul_comm 3 i,mul_comm e j,mul_comm f k]
  | coprime a b ha hb hcop ihA ihB =>
    intro hx h
    have ha0:a≠0:=by omega
    have hb0:b≠0:=by omega
    have hA:∀ p:ℕ,p.Prime → p∣a → ∃ i j k:ℕ,a.factorization p=3*i+e*j+f*k:=by
      intro p hp hpd
      have hnd:¬p∣b:=fun H=>(Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd H) hcop
      obtain ⟨i,j,k,hEq⟩:=h p hp (dvd_mul_of_dvd_left hpd _)
      rw[Nat.factorization_mul ha0 hb0,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd,add_zero] at hEq
      exact ⟨i,j,k,hEq⟩
    have hB:∀ p:ℕ,p.Prime → p∣b → ∃ i j k:ℕ,b.factorization p=3*i+e*j+f*k:=by
      intro p hp hpd
      have hnd:¬p∣a:=fun H=>(Nat.not_coprime_of_dvd_of_dvd hp.one_lt H hpd) hcop
      obtain ⟨i,j,k,hEq⟩:=h p hp (dvd_mul_of_dvd_right hpd _)
      rw[Nat.factorization_mul ha0 hb0,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd,zero_add] at hEq
      exact ⟨i,j,k,hEq⟩
    obtain ⟨u,v,w,hu,hv,hw,hU⟩:=ihA (by omega) hA
    obtain ⟨X,Y,Z,hX,hY,hZ,hV⟩:=ihB (by omega) hB
    refine ⟨u*X,v*Y,w*Z,Nat.mul_pos hu hX,Nat.mul_pos hv hY,Nat.mul_pos hw hZ,?_⟩
    rw[hU,hV,mul_pow,mul_pow,mul_pow]
    ring

private theorem three_rep236 {x:ℕ}(h:fullThree236 x):
    ∃ a b c:ℕ,0 < a ∧ 0 < b ∧ 0 < c ∧ x=a^3*b^4*c^5 := by
  apply exponent_rep236 4 5 x h.1
  intro p hp hP
  have H := (hp.pow_dvd_iff_le_factorization h.1.ne').mp (h.2 p hp hP)
  let k:=x.factorization p
  change 3≤k at H
  change ∃ i j l:ℕ,k=3*i+4*j+5*l
  by_cases hm:k%3=0
  · exact ⟨k/3,0,0,by omega⟩
  by_cases hm':k%3=1
  · exact ⟨(k-4)/3,1,0,by omega⟩
  · exact ⟨(k-5)/3,0,1,by omega⟩

private theorem nofour_rep236 {x:ℕ}(h:fullNoFour236 x):
    ∃ a b c:ℕ,0 < a ∧ 0 < b ∧ 0 < c ∧ x=a^3*b^5*c^7 := by
  apply exponent_rep236 5 7 x h.1.1
  intro p hp hP
  have H := (hp.pow_dvd_iff_le_factorization h.1.1.ne').mp (h.1.2 p hp hP)
  let k:=x.factorization p
  change 3≤k at H
  have hNe:k≠4:=by
    intro E
    have h4:p^4∣x:=(hp.pow_dvd_iff_le_factorization h.1.1.ne').mpr (by change 4≤k;omega)
    have h5:5≤x.factorization p:=(hp.pow_dvd_iff_le_factorization h.1.1.ne').mp (h.2 p hp h4)
    change 5≤k at h5
    omega
  change ∃ i j l:ℕ,k=3*i+5*j+7*l
  by_cases hm:k%3=0
  · exact ⟨k/3,0,0,by omega⟩
  by_cases hm':k%3=1
  · exact ⟨(k-7)/3,0,1,by omega⟩
  · exact ⟨(k-5)/3,1,0,by omega⟩

private def cubeRoot236 (N:ℕ):ℕ:=Nat.nthRoot 3 N

private theorem cubeRoot_le236 {n N:ℕ}:n≤cubeRoot236 N ↔ n^3≤N :=
  Nat.le_nthRoot_iff (by decide:3≠0)

private theorem cubeRoot_scale236 (N c:ℕ)(hc:0 < c):
    c*cubeRoot236 (N/c^3)≤cubeRoot236 N := by
  apply cubeRoot_le236.mpr
  rw[mul_pow]
  have H:=cubeRoot_le236.mp (le_refl (cubeRoot236 (N/c^3)))
  exact (Nat.mul_le_mul_left (c^3) H).trans (Nat.mul_div_le _ _)

private def cubePairs236 (e N:ℕ):Finset (ℕ×ℕ) :=
  ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter fun z=>
    0 < z.1 ∧ 0 < z.2 ∧ z.1^3*z.2^e≤N

private theorem cube_pair_mem236 {e N a b:ℕ}(he:1≤e):
    (a,b)∈cubePairs236 e N ↔ 0 < a ∧ 0 < b ∧ a^3*b^e≤N := by
  constructor
  · intro H;exact (Finset.mem_filter.mp H).2
  · rintro ⟨ha,hb,hP⟩
    have hpA:a^3≤a^3*b^e:=by
      have H:=Nat.mul_le_mul_left (a^3) (Nat.succ_le_of_lt (pow_pos hb e))
      change a^3*1≤a^3*b^e at H
      rwa[mul_one] at H
    have hpB:b^e≤a^3*b^e:=by
      have H:=Nat.mul_le_mul_right (b^e) (Nat.succ_le_of_lt (pow_pos ha 3))
      change 1*b^e≤a^3*b^e at H
      rwa[one_mul] at H
    have ha3:a≤a^3:=by simpa only[pow_one] using Nat.pow_le_pow_right ha (by decide:1≤3)
    have hbE:b≤b^e:=by simpa only[pow_one] using Nat.pow_le_pow_right hb he
    have haN:a≤N:=ha3.trans (hpA.trans hP)
    have hbN:b≤N:=hbE.trans (hpB.trans hP)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,ha,hb,hP⟩

private theorem cube_pair_small236 (e N d:ℕ)(he:1≤e):
    ((cubePairs236 e N).filter fun z=>z.2 < d).card≤(d-1)*cubeRoot236 N := by
  classical
  calc
    _≤((Finset.range (cubeRoot236 N)) ×ˢ (Finset.range (d-1))).card:=by
      apply Finset.card_le_card_of_injOn (fun z:ℕ×ℕ=>(z.1-1,z.2-1))
      · rintro ⟨a,b⟩ hZ
        obtain ⟨hZ,hbd⟩:=Finset.mem_filter.mp hZ
        obtain ⟨ha,hb,hP⟩:=(cube_pair_mem236 he).mp hZ
        have hA:a^3≤N:=by
          have H:=Nat.mul_le_mul_left (a^3) (Nat.succ_le_of_lt (pow_pos hb e))
          change a^3*1≤a^3*b^e at H
          rw[mul_one] at H
          exact H.trans hP
        have J:=cubeRoot_le236.mpr hA
        change b < d at hbd
        change (a-1,b-1)∈Finset.range (cubeRoot236 N) ×ˢ Finset.range (d-1)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
      · rintro ⟨a,b⟩ hA ⟨v,w⟩ hB hEq
        obtain ⟨ha,hb,_⟩:=(cube_pair_mem236 he).mp (Finset.mem_filter.mp hA).1
        obtain ⟨hv,hw,_⟩:=(cube_pair_mem236 he).mp (Finset.mem_filter.mp hB).1
        simp only[Prod.mk.injEq] at hEq ⊢
        exact ⟨by omega,by omega⟩
    _=_:=by simp[Finset.card_product,mul_comm]

private theorem cube_pair_large236 (e N d c:ℕ)(he:1≤e)(hd:0 < d)(hc:0 < c)(hscale:c^3≤d^e):
    ((cubePairs236 e N).filter fun z=>¬z.2 < d).card≤d*(cubePairs236 e (N/c^3)).card := by
  classical
  calc
    _≤((cubePairs236 e (N/c^3)) ×ˢ Finset.range d).card:=by
      apply Finset.card_le_card_of_injOn (fun z:ℕ×ℕ=>((z.1,z.2/d),z.2%d))
      · rintro ⟨a,b⟩ hz
        obtain ⟨hZ,hbd⟩:=Finset.mem_filter.mp hz
        obtain ⟨ha,hb,hP⟩:=(cube_pair_mem236 he).mp hZ
        have hB:0 < b/d:=Nat.div_pos (by omega) hd
        have H:=Nat.mul_le_mul_left (a^3) (Nat.pow_le_pow_left (Nat.mul_div_le b d) e)
        rw[mul_pow] at H
        have I:=Nat.mul_le_mul_left (a^3*(b/d)^e) hscale
        have J:(a^3*(b/d)^e)*(c^3)≤N:=by nlinarith only[H,hP,I]
        have hDiv: a^3*(b/d)^e≤N/c^3:=(Nat.le_div_iff_mul_le (pow_pos hc 3)).mpr J
        exact Finset.mem_product.mpr ⟨(cube_pair_mem236 he).mpr ⟨ha,hB,hDiv⟩,
          Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
      · rintro ⟨a,b⟩ _ ⟨v,w⟩ _ hEq
        simp only[Prod.mk.injEq] at hEq ⊢
        have H:=Nat.mod_add_div b d
        have I:=Nat.mod_add_div w d
        rw[hEq.1.2,hEq.2] at H
        exact ⟨hEq.1.1,H.symm.trans I⟩
    _=_:=by simp[Finset.card_product,mul_comm]

private theorem cube_pair_zero236 (e:ℕ):cubePairs236 e 0=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have H:=Finset.mem_filter.mp hz
  have J:=Finset.mem_range.mp (Finset.mem_product.mp H.1).1
  have P:=H.2.1
  omega

private theorem cube_pair_count236 (e d c K:ℕ)
    (he:1≤e)(hd:2≤d)(hc:2≤c)(hscale:c^3≤d^e)
    (hcoef:c*(d-1)+d*K≤c*K):
    ∀ N:ℕ,(cubePairs236 e N).card≤K*cubeRoot236 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N=0
    · subst N
      rw[cube_pair_zero236,Finset.card_empty]
      exact Nat.zero_le _
    have hc3:1 < c^3:=by
      have H:(2:ℕ)^3≤c^3:=Nat.pow_le_pow_left hc _
      omega
    have hDiv:N/c^3 < N:=Nat.div_lt_self (by omega) hc3
    have hS:=cube_pair_small236 e N d he
    have hL:=cube_pair_large236 e N d c he (by omega) (by omega) hscale
    have hI:=ih (N/c^3) hDiv
    have hScale:=cubeRoot_scale236 N c (by omega)
    have hPart:=Finset.card_filter_add_card_filter_not (s:=cubePairs236 e N) (fun z=>z.2 < d)
    have hBound:(cubePairs236 e N).card≤(d-1)*cubeRoot236 N+d*(K*cubeRoot236 (N/c^3)):=by
      have H:=Nat.mul_le_mul_left d hI
      omega
    have H:=Nat.mul_le_mul_left c hBound
    have J:=Nat.mul_le_mul_left (d*K) hScale
    have L:=Nat.mul_le_mul_right (cubeRoot236 N) hcoef
    exact Nat.le_of_mul_le_mul_left (by nlinarith only[H,J,L]) (by omega:0 < c)

private def cubeTriples236 (e f N:ℕ):Finset ((ℕ×ℕ)×ℕ) :=
  ((cubePairs236 e N) ×ˢ (Finset.range (N+1))).filter fun z=>
    0 < z.2 ∧ z.1.1^3*z.1.2^e*z.2^f≤N

private theorem cube_triple_mem236 {e f N a b c:ℕ}(he:1≤e)(hf:1≤f):
    ((a,b),c)∈cubeTriples236 e f N ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ a^3*b^e*c^f≤N := by
  constructor
  · intro H
    obtain ⟨H,hc,hP⟩:=Finset.mem_filter.mp H
    obtain ⟨ha,hb,_⟩:=(cube_pair_mem236 he).mp (Finset.mem_product.mp H).1
    exact ⟨ha,hb,hc,hP⟩
  · rintro ⟨ha,hb,hc,hP⟩
    have H:=Nat.mul_le_mul_left (a^3*b^e) (Nat.succ_le_of_lt (pow_pos hc f))
    change (a^3*b^e)*1≤a^3*b^e*c^f at H
    rw[mul_one] at H
    have I:=Nat.mul_le_mul_right (c^f) (Nat.succ_le_of_lt (Nat.mul_pos (pow_pos ha 3) (pow_pos hb e)))
    change 1*c^f≤a^3*b^e*c^f at I
    rw[one_mul] at I
    have hCpow:c≤c^f:=by simpa only[pow_one] using Nat.pow_le_pow_right hc hf
    have hC:c≤N:=hCpow.trans (I.trans hP)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(cube_pair_mem236 he).mpr ⟨ha,hb,H.trans hP⟩,Finset.mem_range.mpr (by omega)⟩,hc,hP⟩

private theorem cube_triple_small236 (e f N d:ℕ):
    ((cubeTriples236 e f N).filter fun z=>z.2 < d).card≤(d-1)*(cubePairs236 e N).card:=by
  classical
  calc
    _≤((cubePairs236 e N) ×ˢ Finset.range (d-1)).card:=by
      apply Finset.card_le_card_of_injOn (fun z:(ℕ×ℕ)×ℕ=>(z.1,z.2-1))
      · intro z hz
        obtain ⟨H,hD⟩:=Finset.mem_filter.mp hz
        obtain ⟨H,hP,_⟩:=Finset.mem_filter.mp H
        change (z.1,z.2-1) ∈ cubePairs236 e N ×ˢ Finset.range (d-1)
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp H).1,Finset.mem_range.mpr (by omega)⟩
      · intro u hu v hv hEq
        have hU:0 < u.2:=(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
        have hV:0 < v.2:=(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
        simp only[Prod.mk.injEq] at hEq
        exact Prod.ext hEq.1 (by omega)
    _=_:=by simp[Finset.card_product,mul_comm]

private theorem cube_triple_large236 (e f N d c:ℕ)(he:1≤e)(hf:1≤f)(hd:0 < d)(hc:0 < c)
    (hscale:c^3≤d^f):
    ((cubeTriples236 e f N).filter fun z=>¬z.2 < d).card≤d*(cubeTriples236 e f (N/c^3)).card:=by
  classical
  calc
    _≤((cubeTriples236 e f (N/c^3)) ×ˢ Finset.range d).card:=by
      apply Finset.card_le_card_of_injOn (fun z:(ℕ×ℕ)×ℕ=>((z.1,z.2/d),z.2%d))
      · rintro ⟨⟨a,b⟩,w⟩ hz
        obtain ⟨H,hwd⟩:=Finset.mem_filter.mp hz
        obtain ⟨ha,hb,hw,hP⟩:=(cube_triple_mem236 he hf).mp H
        have hw0:0 < w/d:=Nat.div_pos (by omega) hd
        have J:=Nat.mul_le_mul_left (a^3*b^e) (Nat.pow_le_pow_left (Nat.mul_div_le w d) f)
        rw[mul_pow] at J
        have I:=Nat.mul_le_mul_left (a^3*b^e*(w/d)^f) hscale
        have K:(a^3*b^e*(w/d)^f)*c^3≤N:=by nlinarith only[J,I,hP]
        have K':a^3*b^e*(w/d)^f≤N/c^3:=(Nat.le_div_iff_mul_le (pow_pos hc 3)).mpr K
        exact Finset.mem_product.mpr ⟨(cube_triple_mem236 he hf).mpr ⟨ha,hb,hw0,K'⟩,
          Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
      · rintro ⟨u,w⟩ _ ⟨v,z⟩ _ hEq
        simp only[Prod.mk.injEq] at hEq ⊢
        have H:=Nat.mod_add_div w d
        have I:=Nat.mod_add_div z d
        rw[hEq.1.2,hEq.2] at H
        exact ⟨hEq.1.1,H.symm.trans I⟩
    _=_:=by simp[Finset.card_product,mul_comm]

private theorem cube_triple_count236 (e f d c K M:ℕ)
    (he:1≤e)(hf:1≤f)(hd:2≤d)(hc:2≤c)(hscale:c^3≤d^f)
    (hcoef:c*(d-1)*K+d*M≤c*M)
    (hPair:∀ N,(cubePairs236 e N).card≤K*cubeRoot236 N):
    ∀ N:ℕ,(cubeTriples236 e f N).card≤M*cubeRoot236 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N=0
    · subst N
      simp[cubeTriples236,cube_pair_zero236]
    have hc3:1 < c^3:=by
      have H:(2:ℕ)^3≤c^3:=Nat.pow_le_pow_left hc _
      omega
    have hDiv:N/c^3 < N:=Nat.div_lt_self (by omega) hc3
    have hS:=cube_triple_small236 e f N d
    have hL:=cube_triple_large236 e f N d c he hf (by omega) (by omega) hscale
    have hI:=ih (N/c^3) hDiv
    have hScale:=cubeRoot_scale236 N c (by omega)
    have hPart:=Finset.card_filter_add_card_filter_not (s:=cubeTriples236 e f N) (fun z=>z.2 < d)
    have hBound:(cubeTriples236 e f N).card≤(d-1)*(K*cubeRoot236 N)+d*(M*cubeRoot236 (N/c^3)):=by
      have H:=Nat.mul_le_mul_left d hI
      have I:=Nat.mul_le_mul_left (d-1) (hPair N)
      omega
    have H:=Nat.mul_le_mul_left c hBound
    have J:=Nat.mul_le_mul_left (d*M) hScale
    have L:=Nat.mul_le_mul_right (cubeRoot236 N) hcoef
    exact Nat.le_of_mul_le_mul_left (by nlinarith only[H,J,L]) (by omega:0 < c)

private def cubeValueSet236 (e f N:ℕ):Finset ℕ :=
  (cubeTriples236 e f N).image fun z=>z.1.1^3*z.1.2^e*z.2^f

private theorem three_mem236 {N x:ℕ}(h:fullThree236 x)(hN:x≤N):
    x∈cubeValueSet236 4 5 N := by
  obtain ⟨a,b,c,ha,hb,hc,hEq⟩:=three_rep236 h
  apply Finset.mem_image.mpr
  exact ⟨((a,b),c),(cube_triple_mem236 (by decide) (by decide)).mpr ⟨ha,hb,hc,hEq ▸ hN⟩,hEq.symm⟩

private theorem nofour_mem236 {N x:ℕ}(h:fullNoFour236 x)(hN:x≤N):
    x∈cubeValueSet236 5 7 N := by
  obtain ⟨a,b,c,ha,hb,hc,hEq⟩:=nofour_rep236 h
  apply Finset.mem_image.mpr
  exact ⟨((a,b),c),(cube_triple_mem236 (by decide) (by decide)).mpr ⟨ha,hb,hc,hEq ▸ hN⟩,hEq.symm⟩

theorem three_count236 (N:ℕ):(cubeValueSet236 4 5 N).card≤42*cubeRoot236 N :=
  Finset.card_image_le.trans (cube_triple_count236 4 5 2 3 14 42 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (cube_pair_count236 4 8 16 14 (by decide) (by decide) (by decide) (by decide) (by decide)) N)

theorem nofour_count236 (N:ℕ):(cubeValueSet236 5 7 N).card≤5*cubeRoot236 N :=
  Finset.card_image_le.trans (cube_triple_count236 5 7 2 5 3 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (cube_pair_count236 5 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)) N)

/-- Consecutive no-new visits, measured at their endpoint. This
avoids making any assertion about time density from height alone. -/
private noncomputable def doubleVisit236 (n N k:ℕ):Finset ℕ := by
  classical
  exact (Finset.range k).filter fun i=>g^[i+2] n≤N ∧
    NoNewPrime212 (g^[i] n) ∧ NoNewPrime212 (g^[i+1] n)

private noncomputable def tripleVisit236 (n N k:ℕ):Finset ℕ := by
  classical
  exact (Finset.range k).filter fun i=>g^[i+3] n≤N ∧
    NoNewPrime212 (g^[i] n) ∧ NoNewPrime212 (g^[i+1] n) ∧ NoNewPrime212 (g^[i+2] n)

private theorem injective_pos236 {n:ℕ}
    (hinj:Function.Injective (fun i:ℕ=>g^[i] n))(i:ℕ):0 < g^[i] n := by
  by_contra! h
  have E:g^[i] n=0:=by omega
  have F:g^[i+1] n=0:=by rw[Function.iterate_succ_apply',E,g_zero]
  have Z:=hinj (E.trans F.symm)
  omega

private theorem orbit_double_full236 {n:ℕ}
    (hinj:Function.Injective (fun i:ℕ=>g^[i] n))(i:ℕ)
    (h0:NoNewPrime212 (g^[i] n))(h1:NoNewPrime212 (g^[i+1] n)):
    fullThree236 (g^[i+2] n) := by
  have hp0:0 < g (g^[i] n):=by
    simpa only[Function.iterate_succ_apply'] using injective_pos236 hinj (i+1)
  have hp1:0 < g (g^[i+1] n):=by
    simpa only[show i+2=(i+1)+1 by omega,Function.iterate_succ_apply'] using injective_pos236 hinj (i+2)
  have H:=no_new_powerful_image230 hp0 h0
  have H':powerful230 (g^[i+1] n):=by simpa only[Function.iterate_succ_apply'] using H
  rw[show i+2=(i+1)+1 by omega,Function.iterate_succ_apply']
  exact powerful_step_three236 H' hp1 h1

private theorem orbit_triple_full236 {n:ℕ}
    (hinj:Function.Injective (fun i:ℕ=>g^[i] n))(i:ℕ)
    (h0:NoNewPrime212 (g^[i] n))(h1:NoNewPrime212 (g^[i+1] n))
    (h2:NoNewPrime212 (g^[i+2] n)):
    fullNoFour236 (g^[i+3] n) := by
  have hp:0 < g (g^[i+2] n):=by
    simpa only[show i+3=(i+2)+1 by omega,Function.iterate_succ_apply'] using injective_pos236 hinj (i+3)
  rw[show i+3=(i+2)+1 by omega,Function.iterate_succ_apply']
  exact three_full_step_no_four236 (orbit_double_full236 hinj i h0 h1) hp h2

theorem orbit_double_count236 {n:ℕ}(hinj:Function.Injective (fun i:ℕ=>g^[i] n))(N k:ℕ):
    (doubleVisit236 n N k).card≤42*cubeRoot236 N := by
  classical
  calc
    _≤(cubeValueSet236 4 5 N).card:=by
      apply Finset.card_le_card_of_injOn (fun i=>g^[i+2] n)
      · intro i hi
        have H: g^[i+2] n≤N ∧ NoNewPrime212 (g^[i] n) ∧ NoNewPrime212 (g^[i+1] n):=
          (Finset.mem_filter.mp hi).2
        exact three_mem236 (orbit_double_full236 hinj i H.2.1 H.2.2) H.1
      · intro i _ j _ E
        have H:=hinj E
        omega
    _≤_:=three_count236 N

theorem orbit_triple_count236 {n:ℕ}(hinj:Function.Injective (fun i:ℕ=>g^[i] n))(N k:ℕ):
    (tripleVisit236 n N k).card≤5*cubeRoot236 N := by
  classical
  calc
    _≤(cubeValueSet236 5 7 N).card:=by
      apply Finset.card_le_card_of_injOn (fun i=>g^[i+3] n)
      · intro i hi
        have H:g^[i+3] n≤N ∧ NoNewPrime212 (g^[i] n) ∧ NoNewPrime212 (g^[i+1] n) ∧ NoNewPrime212 (g^[i+2] n):=
          (Finset.mem_filter.mp hi).2
        exact nofour_mem236 (orbit_triple_full236 hinj i H.2.1 H.2.2.1 H.2.2.2) H.1
      · intro i _ j _ E
        have H:=hinj E
        omega
    _≤_:=nofour_count236 N

/-- A stretch of no-new steps below height N is at most cubic-root
long (up to three boundary terms), strengthening the earlier
square-root bound for all no-new visits. -/
theorem triple_stretch236 {n:ℕ}(hinj:Function.Injective (fun i:ℕ=>g^[i] n))
    (N k:ℕ)(h:∀ i < k,g^[i] n≤N ∧ NoNewPrime212 (g^[i] n)):
    k≤5*cubeRoot236 N+3 ∧ (k-3)^3≤125*N := by
  classical
  have hSet:tripleVisit236 n N (k-3)=Finset.range (k-3):=by
    ext i
    simp only[tripleVisit236,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun H=>H.1,fun H=>⟨H,(h (i+3) (by omega)).1,
      (h i (by omega)).2,(h (i+1) (by omega)).2,(h (i+2) (by omega)).2⟩⟩
  have hB:=orbit_triple_count236 hinj N (k-3)
  rw[hSet,Finset.card_range] at hB
  have H:=Nat.pow_le_pow_left hB 3
  rw[show (5*cubeRoot236 N)^3=125*(cubeRoot236 N)^3 by ring] at H
  exact ⟨by omega,H.trans (Nat.mul_le_mul_left 125 (cubeRoot_le236.mp le_rfl))⟩

private def OrbitCubeFull236 (n:ℕ):Prop :=
  (∀ N k,(doubleVisit236 n N k).card≤42*cubeRoot236 N) ∧
  (∀ N k,(tripleVisit236 n N k).card≤5*cubeRoot236 N) ∧
  (∀ i j,(∀ p:ℕ,p.Prime → p∣g^[i] n → p^j∣g^[i] n) →
    NoNewPrime212 (g^[i] n) → ∃ p:ℕ,p.Prime ∧ p^(j+1)∣csqrt (g^[i] n))

private theorem orbit_cube_full236 {n:ℕ}
    (hinj:Function.Injective (fun i:ℕ=>g^[i] n)):OrbitCubeFull236 n := by
  refine ⟨orbit_double_count236 hinj,orbit_triple_count236 hinj,?_⟩
  intro i j hFull hNo
  by_contra! H
  have hp:0 < g (g^[i] n):=by
    simpa only[Function.iterate_succ_apply'] using injective_pos236 hinj (i+1)
  have K:=full_root_terminal236 j (injective_pos236 hinj i) hFull hp hNo H
  have J:=injective_pos236 hinj (i+2)
  rw[show i+2=(i+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply',K] at J
  omega


/-- Only the portions of the prior lower and upper expansion sectors
that evade the explicit screen remain. -/
def H1 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → 2 * d ≤ m →
    ¬ReturnScreen191 m d → ReverseBarrier200 m d →
    ComponentMinimum201 (m^2-(m+d)) →
    OrbitAbove200 (m^2-(m + d)) → Function.Injective (fun t:ℕ=> g^[t] (m^2-(m + d))) → NoPrimePowerImage210 (m^2-(m+d)) → PrimeTransport212 (m^2-(m+d)) → RadicalTransport214 (m^2-(m+d)) → ExactScale220 (m^2-(m+d)) → OrbitScarcity226 (m^2-(m+d)) → OrbitPowerful230 (m^2-(m+d)) → OrbitCubeFull236 (m^2-(m+d)) → DenseRuns210 (m^2-(m+d)) → HeightEscape204 (m^2-(m+d)) → SmoothEscape204 (m^2-(m+d)) → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m + d)) ≤ B

def H2 : Prop :=
  ∀ m d : ℕ, 10 < m → 3 ≤ d → d ≤ m-2 → m < 2 * d →
    ¬ReturnScreen191 m d → ReverseBarrier200 m d →
    ComponentMinimum201 (m^2-(m+d)) →
    OrbitAbove200 (m^2-(m + d)) → Function.Injective (fun t:ℕ=> g^[t] (m^2-(m + d))) → NoPrimePowerImage210 (m^2-(m+d)) → PrimeTransport212 (m^2-(m+d)) → RadicalTransport214 (m^2-(m+d)) → ExactScale220 (m^2-(m+d)) → OrbitScarcity226 (m^2-(m+d)) → OrbitPowerful230 (m^2-(m+d)) → OrbitCubeFull236 (m^2-(m+d)) → DenseRuns210 (m^2-(m+d)) → HeightEscape204 (m^2-(m+d)) → SmoothEscape204 (m^2-(m+d)) → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m^2-(m + d)) ≤ B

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
          · exact h1 m d hm hd3 hD hB hS hBarrier hMin hAbove hInj (no_prime_power_image210 _ (by omega) hAbove) (injective_prime_transport212 hInj) (injective_radical_transport214 hInj) (injective_exact_scale220 hInj) (injective_orbit_scarcity226 hInj) (orbit_no_new_root_bound230 hInj) (orbit_cube_full236 hInj) (dense_runs210 hInj) (height_escape204 hInj) (smooth_escape_family204 hInj)
          · exact h2 m d hm hd3 hD (by omega) hS hBarrier hMin hAbove hInj (no_prime_power_image210 _ (by omega) hAbove) (injective_prime_transport212 hInj) (injective_radical_transport214 hInj) (injective_exact_scale220 hInj) (injective_orbit_scarcity226 hInj) (orbit_no_new_root_bound230 hInj) (orbit_cube_full236 hInj) (dense_runs210 hInj) (height_escape204 hInj) (smooth_escape_family204 hInj)

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1.H2 :=
  fun h1 h2 n _ => all_bounded191 h1 h2 n
end OMA.R_oeis_a219960_R1_H2_R3
