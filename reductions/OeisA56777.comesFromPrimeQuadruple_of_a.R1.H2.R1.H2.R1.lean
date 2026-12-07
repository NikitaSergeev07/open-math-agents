import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace A056777.Global


-- GlobalDeficit
private def sg (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def defect (n : ℕ) : ℤ := (sg n : ℤ)+n.totient-2*(n:ℤ)

private def lowerDefect (n : ℕ) : ℤ := (n:ℤ)-n.totient

private def upperDefect (n : ℕ) : ℤ := (sg n : ℤ)-n

theorem upper_pos (n : ℕ) (hn : 1 < n) : 0 < upperDefect n := by
  have H : ({1,n}:Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have W := Finset.sum_le_sum_of_subset_of_nonneg H (fun x _ _ => Nat.zero_le x)
    (f:=fun x : ℕ => x)
  rw [Finset.sum_insert (by simpa using (show 1 ≠ n by omega)),Finset.sum_singleton] at W
  rw [upperDefect,sg,ArithmeticFunction.sigma_one_apply]
  have K : (n:ℤ) < ((∑ x ∈ n.divisors,x : ℕ):ℤ) := by exact_mod_cast (show n < ∑ x ∈ n.divisors,x by omega)
  linarith only [K]

theorem lower_pos (n : ℕ) (hn : 1 < n) : 0 < lowerDefect n := by
  unfold lowerDefect
  have K : (n.totient:ℤ) < (n:ℤ) := by exact_mod_cast (Nat.totient_lt n hn)
  linarith only [K]

theorem defect_coprime (a b : ℕ) (h : a.Coprime b) :
    defect (a*b)=(a:ℤ)*defect b+b*defect a+upperDefect a*upperDefect b+
      lowerDefect a*lowerDefect b := by
  unfold defect upperDefect lowerDefect sg
  rw [Nat.totient_mul h,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

theorem defect_prime_pow (p k : ℕ) (hp : p.Prime) :
    defect (p^(k+1))=∑ j ∈ Finset.range k,(p:ℤ)^j := by
  unfold defect sg
  rw [Nat.totient_prime_pow_succ hp,ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  push_cast [Nat.cast_sub hp.one_lt.le]
  ring

private theorem base_cases (n : ℕ) :
    0 ≤ defect n ∧
    (defect n=0 → n ≤ 1 ∨ n.Prime) ∧
    (defect n=1 → ∃ p : ℕ, p.Prime ∧ n=p^2) ∧
    (defect n=2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n=p*q) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => norm_num [defect,sg]
  | prime_pow p k hp =>
    rcases k with _|k
    · norm_num [defect,sg]
    · have E := defect_prime_pow p k hp
      change defect (p^(k+1))=_ at E
      rw [E]
      rcases k with _|k
      · simpa using And.intro (show (0:ℤ) ≤ 0 by decide) (Or.inr hp)
      · rcases k with _|k
        · change (0:ℤ) ≤ (∑ j ∈ Finset.range 1,(p:ℤ)^j) ∧ _
          have U : (∑ j ∈ Finset.range 1,(p:ℤ)^j)=1 := by simp
          rw [U]
          exact ⟨by decide,fun h=>(by omega : False).elim,fun _=>⟨p,hp,rfl⟩,
            fun h=>(by omega : False).elim⟩
        · have P0 : (0:ℤ) ≤ p := by positivity
          have P2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
          have H : 0 ≤ ∑ j ∈ Finset.range k,(p:ℤ)^j :=
            Finset.sum_nonneg (fun j _=>pow_nonneg P0 j)
          have R : (3:ℤ) ≤ ∑ j ∈ Finset.range (k+1+1),(p:ℤ)^j := by
            rw [← Finset.sum_range_reflect]
            rw [Finset.sum_range_succ,Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel]
            have H' : 0 ≤ ∑ x ∈ Finset.range k,(p:ℤ)^((k+1+1)-1-x) :=
              Finset.sum_nonneg (fun j _=>pow_nonneg P0 _)
            norm_num at *
            omega
          change 0 ≤ (∑ j ∈ Finset.range (k+1+1),(p:ℤ)^j) ∧ _
          exact ⟨by omega,fun e=>(by omega : False).elim,
            fun e=>(by omega : False).elim,fun e=>(by omega : False).elim⟩
  | coprime a b ha hb h ab bb =>
    have A : (2:ℤ) ≤ a := by exact_mod_cast ha
    have B : (2:ℤ) ≤ b := by exact_mod_cast hb
    have U : (1:ℤ) ≤ upperDefect a*upperDefect b :=
      mul_le_mul (show 1 ≤ upperDefect a from upper_pos a ha)
        (show 1 ≤ upperDefect b from upper_pos b hb) (by decide)
        (show 0 ≤ upperDefect a from (upper_pos a ha).le)
    have L : (1:ℤ) ≤ lowerDefect a*lowerDefect b :=
      mul_le_mul (show 1 ≤ lowerDefect a from lower_pos a ha)
        (show 1 ≤ lowerDefect b from lower_pos b hb) (by decide)
        (show 0 ≤ lowerDefect a from (lower_pos a ha).le)
    have PA := mul_nonneg (by omega : (0:ℤ) ≤ a) bb.1
    have PB := mul_nonneg (by omega : (0:ℤ) ≤ b) ab.1
    have F := defect_coprime a b h
    refine ⟨by linarith only [F,PA,PB,U,L],fun e=>(by linarith only [F,PA,PB,U,L,e] : False).elim,
      fun e=>(by linarith only [F,PA,PB,U,L,e] : False).elim,?_⟩
    intro eq
    have NA : defect a=0 := by
      by_contra C
      have EA := mul_pos (show (0:ℤ) < b by omega) (show 0 < defect a by omega)
      linarith only [PA,EA,U,L,F,eq]
    have NB : defect b=0 := by
      by_contra C
      have EB := mul_pos (show (0:ℤ) < a by omega) (show 0 < defect b by omega)
      linarith only [PB,EB,U,L,F,eq]
    have Ha := (ab.2.1 NA).resolve_left (by omega)
    have Hb := (bb.2.1 NB).resolve_left (by omega)
    have Hne : a ≠ b := by
      rintro rfl
      have H : a.gcd a=1 := h
      rw [Nat.gcd_self] at H
      omega
    exact ⟨a,b,Ha,Hb,Hne,rfl⟩

theorem small_defect_classification (n : ℕ) :
    0 ≤ defect n ∧ (defect n=0 → n ≤ 1 ∨ n.Prime) ∧
    (defect n=1 → ∃ p : ℕ, p.Prime ∧ n=p^2) ∧
    (defect n=2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n=p*q) := base_cases n

private def productDefect (n : ℕ) : ℤ := (n:ℤ)^2-(sg n:ℤ)*n.totient


-- GlobalDeficitBound
theorem upper_square_bounds_composite (n : ℕ) (hn : 1 < n) (np : ¬n.Prime) :
    (n:ℤ) ≤ upperDefect n^2 := by
  let p := n.minFac
  let k := n/p
  have P : 2 ≤ p := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have N : p*k=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have K : p ≤ k := Nat.minFac_le_div (by omega) np
  have pk : k ≤ n := by
    have H := Nat.le_mul_of_pos_left k (by omega : 0 < p)
    omega
  have kl : k < n := by
    have H := Nat.mul_le_mul_right k P
    omega
  have H : ({k,n}:Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨⟨p,by simpa [Nat.mul_comm] using N.symm⟩,by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have T := Finset.sum_le_sum_of_subset_of_nonneg H (fun x _ _ => Nat.zero_le x)
    (f:=fun x : ℕ => x)
  rw [Finset.sum_insert (by simpa using (show k ≠ n by omega)),Finset.sum_singleton] at T
  have R : (k:ℤ) ≤ upperDefect n := by
    unfold upperDefect sg
    rw [ArithmeticFunction.sigma_one_apply]
    have W : (k:ℤ)+(n:ℤ) ≤ ((∑ x ∈ n.divisors,x : ℕ):ℤ) := by exact_mod_cast T
    omega
  have J : n ≤ k^2 := by
    rw [←N,pow_two]
    exact Nat.mul_le_mul_right k K
  have W := pow_le_pow_left₀ (show (0:ℤ) ≤ k by positivity) R 2
  exact le_trans (by exact_mod_cast J) W

theorem defect_coprime_composite_bound (a b : ℕ) (ha : 1 < a)
    (hb : 1 < b) (h : a.Coprime b) (na : ¬a.Prime) :
    27*(a:ℤ)*b ≤ 4*defect (a*b)^3 := by
  let x := upperDefect a
  let y : ℤ := b
  have a0 : (0:ℤ) ≤ a := by positivity
  have y0 : 0 ≤ y := by positivity
  have x0 : 0 ≤ x := (upper_pos a ha).le
  have F := defect_coprime a b h
  have A := (small_defect_classification a)
  have B := (small_defect_classification b)
  have A1 : 1 ≤ defect a := by
    by_contra! hA
    have e : defect a=0 := by omega
    exact na ((A.2.1 e).resolve_left (by omega))
  have BA := mul_le_mul_of_nonneg_left A1 y0
  have XB := mul_le_mul_of_nonneg_left
    (show 1 ≤ upperDefect b from upper_pos b hb) x0
  have LA := mul_nonneg (lower_pos a ha).le (lower_pos b hb).le
  have AB := mul_nonneg a0 B.1
  have H : x+y ≤ defect (a*b) := by
    dsimp [x,y] at *
    nlinarith only [BA,XB,LA,AB,F]
  have C := pow_le_pow_left₀ (add_nonneg x0 y0) H 3
  have X := mul_le_mul_of_nonneg_right (upper_square_bounds_composite a ha na) y0
  have AM := mul_nonneg (add_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 4) x0) y0)
    (sq_nonneg (x-2*y))
  change (a:ℤ)*y ≤ x^2*y at X
  nlinarith only [AM,X,C]

theorem defect_power_bound (p k : ℕ) (hp : p.Prime) :
    ((p^(k+3):ℕ):ℤ) ≤ defect (p^(k+3))^3 := by
  have E := defect_prime_pow p (k+2) hp
  have J : (p:ℤ)^(k+1) ≤ defect (p^(k+3)) := by
    rw [show k+3=k+2+1 by omega,E]
    apply Finset.single_le_sum (fun i hi=>pow_nonneg (by positivity) i)
    simp
  have H := pow_le_pow_left₀ (show (0:ℤ) ≤ (p:ℤ)^(k+1) by positivity) J 3
  rw [←pow_mul] at H
  have P : (1:ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  have X := pow_le_pow_right₀ P (show k+3 ≤ (k+1)*3 by omega)
  push_cast
  exact le_trans X H

theorem large_defect_cubic_bound (n : ℕ) (hd : 3 ≤ defect n) :
    (n:ℤ) ≤ defect n^3 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => norm_num [defect,sg] at hd
  | prime_pow p k hp =>
    have H : 3 ≤ k := by
      by_contra! q
      interval_cases k
      · norm_num [defect,sg] at hd
      · have W := defect_prime_pow p 0 hp
        norm_num at W hd
        omega
      · have W := defect_prime_pow p 1 hp
        norm_num at W hd
        omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le H
    simpa [Nat.add_comm] using defect_power_bound p i hp
  | coprime a b ha hb h _ _ =>
    by_cases pa : a.Prime
    · by_cases pb : b.Prime
      · have W : ∀ t : ℕ, t.Prime →
            defect t=0 ∧ upperDefect t=1 ∧ lowerDefect t=1 := by
          intro t ht
          have D := defect_prime_pow t 0 ht
          have L := Nat.totient_prime ht
          have Y : lowerDefect t=1 := by
            unfold lowerDefect
            rw [L]
            push_cast [Nat.cast_sub ht.one_lt.le]
            ring
          norm_num at D
          have U : upperDefect t=1 := by
            unfold upperDefect lowerDefect defect at *
            omega
          exact ⟨D,U,Y⟩
        obtain ⟨A,U,L⟩ := W a pa
        obtain ⟨B,V,M⟩ := W b pb
        have E := defect_coprime a b h
        rw [A,U,L,B,V,M] at E
        simp at E
        omega
      · have Z := defect_coprime_composite_bound b a hb ha h.symm pb
        rw [mul_comm b a] at Z
        push_cast
        have H : 0 ≤ (a:ℤ)*(b:ℤ) := by positivity
        nlinarith only [Z,H]
    · have Z := defect_coprime_composite_bound a b ha hb h pa
      push_cast
      have H : 0 ≤ (a:ℤ)*(b:ℤ) := by positivity
      nlinarith only [Z,H]


-- GlobalDeficitBlocks
theorem coprime_defect_components (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
    (a:ℤ)+b+1 ≤ upperDefect (a*b) ∧ (a:ℤ)+b-1 ≤ lowerDefect (a*b) ∧
    2 ≤ defect (a*b) := by
  have U1 : (a:ℤ)+1 ≤ (sg a:ℤ) := by have H := upper_pos a ha; unfold upperDefect at H; omega
  have U2 : (b:ℤ)+1 ≤ (sg b:ℤ) := by have H := upper_pos b hb; unfold upperDefect at H; omega
  have L1 : (a.totient:ℤ) ≤ (a:ℤ)-1 := by have H := lower_pos a ha; unfold lowerDefect at H; omega
  have L2 : (b.totient:ℤ) ≤ (b:ℤ)-1 := by have H := lower_pos b hb; unfold lowerDefect at H; omega
  have U := mul_le_mul U1 U2 (by positivity : 0 ≤ (b:ℤ)+1) (by positivity : 0 ≤ (sg a:ℤ))
  have L := mul_le_mul L1 L2 (by positivity : 0 ≤ (b.totient:ℤ)) (by omega : 0 ≤ (a:ℤ)-1)
  have X : (1:ℤ) ≤ upperDefect a*upperDefect b :=
    mul_le_mul (show 1 ≤ upperDefect a from upper_pos a ha)
      (show 1 ≤ upperDefect b from upper_pos b hb) (by decide)
      (upper_pos a ha).le
  have Y : (1:ℤ) ≤ lowerDefect a*lowerDefect b :=
    mul_le_mul (show 1 ≤ lowerDefect a from lower_pos a ha)
      (show 1 ≤ lowerDefect b from lower_pos b hb) (by decide)
      (lower_pos a ha).le
  have A := mul_nonneg (by positivity : 0 ≤ (a:ℤ)) (small_defect_classification b).1
  have B := mul_nonneg (by positivity : 0 ≤ (b:ℤ)) (small_defect_classification a).1
  refine ⟨?_,?_,?_⟩
  · unfold upperDefect sg at *
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
    push_cast
    nlinarith only [U]
  · unfold lowerDefect
    rw [Nat.totient_mul h]
    push_cast
    nlinarith only [L]
  · have F := defect_coprime a b h
    linarith only [A,B,X,Y,F]

private theorem complementary_sums_bound (a b c d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    36*(a*b*c*d) ≤ (a*b+a*c+a*d+b*c+b*d+c*d)^2 := by
  let X := a*b+c*d
  let Y := a*c+b*d
  let Z := a*d+b*c
  let u := min X (min Y Z)
  have U0 : 0 ≤ u := le_min (by dsimp [X]; positivity) <|
    le_min (by dsimp [Y]; positivity) (by dsimp [Z]; positivity)
  have UX : u ≤ X := min_le_left _ _
  have UY : u ≤ Y := le_trans (min_le_right _ _) (min_le_left _ _)
  have UZ : u ≤ Z := le_trans (min_le_right _ _) (min_le_right _ _)
  have AX : 4*(a*b*c*d) ≤ X^2 := by dsimp [X]; nlinarith only [sq_nonneg (a*b-c*d)]
  have AY : 4*(a*b*c*d) ≤ Y^2 := by dsimp [Y]; nlinarith only [sq_nonneg (a*c-b*d)]
  have AZ : 4*(a*b*c*d) ≤ Z^2 := by dsimp [Z]; nlinarith only [sq_nonneg (a*d-b*c)]
  have AU : 4*(a*b*c*d) ≤ u^2 := by
    dsimp [u]
    rcases min_choice X (min Y Z) with h|h
    · rw [h]; exact AX
    · rw [h]
      rcases min_choice Y Z with j|j
      · rw [j]; exact AY
      · rw [j]; exact AZ
  have H := pow_le_pow_left₀ (show 0 ≤ 3*u by omega)
    (show 3*u ≤ X+Y+Z by omega) 2
  dsimp [X,Y,Z] at H
  nlinarith only [H,AU]

theorem defect_four_coprime_blocks (a b c d : ℕ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d) (h : (a*b).Coprime (c*d)) :
    2*((a:ℤ)*b+a*c+a*d+b*c+b*d+c*d)+2 ≤ defect ((a*b)*(c*d)) ∧
    144*((a:ℤ)*b*c*d) ≤ (defect ((a*b)*(c*d))-2)^2 := by
  obtain ⟨U,L,D⟩ := coprime_defect_components a b ha hb hab
  obtain ⟨V,M,E⟩ := coprime_defect_components c d hc hd hcd
  have A := mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ ((a*b:ℕ):ℤ))
  have C := mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ ((c*d:ℕ):ℤ))
  have X := mul_le_mul U V (by positivity : 0 ≤ (c:ℤ)+d+1)
    (by linarith : 0 ≤ upperDefect (a*b))
  have Y := mul_le_mul L M (by omega : 0 ≤ (c:ℤ)+d-1)
    (by omega : 0 ≤ lowerDefect (a*b))
  have F := defect_coprime (a*b) (c*d) h
  push_cast at A C F
  let S : ℤ := (a:ℤ)*b+a*c+a*d+b*c+b*d+c*d
  have T : 2*S+2 ≤ defect ((a*b)*(c*d)) := by
    dsimp [S]
    nlinarith only [A,C,X,Y,F]
  have W := pow_le_pow_left₀ (by dsimp [S]; positivity : 0 ≤ 2*S)
    (show 2*S ≤ defect ((a*b)*(c*d))-2 by omega) 2
  have B := complementary_sums_bound (a:ℤ) b c d (by positivity) (by positivity) (by positivity) (by positivity)
  change 36*((a:ℤ)*b*c*d) ≤ S^2 at B
  exact ⟨T,by nlinarith only [W,B]⟩


-- GlobalDeficitFactorCount
theorem extract_coprime_prime_power (n : ℕ) (hn : 1 < n) :
    ∃ a b : ℕ, 1 < a ∧ a.Coprime b ∧ n=a*b ∧
      n.primeFactors.card=b.primeFactors.card+1 := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have P := Nat.prime_of_mem_primeFactors hp
  have HN : n ≠ 0 := by omega
  have D := P.factorization_pos_of_dvd HN (Nat.dvd_of_mem_primeFactors hp)
  let t := n.factorization p
  let a := p^t
  let b := n/a
  have dt : t ≠ 0 := by dsimp [t]; omega
  have AD : a∣n := Nat.ordProj_dvd n p
  have PN : a*b=n := Nat.mul_div_cancel' AD
  have CP : a.Coprime b := by
    change (p^t).Coprime b
    rw [Nat.coprime_pow_left_iff (by omega : 0 < t),Nat.Prime.coprime_iff_not_dvd P]
    change ¬p∣n/a
    rw [Nat.dvd_div_iff_mul_dvd AD,←Nat.pow_succ]
    exact Nat.pow_succ_factorization_not_dvd HN P
  have A : 1 < a := P.one_lt.trans_le (le_self_pow P.one_lt.le dt)
  have pd : p∉b.primeFactors := by
    intro w
    have V : p∣b := Nat.dvd_of_mem_primeFactors w
    have C : p.Coprime b := (Nat.coprime_pow_left_iff (by omega : 0 < t) p b).mp CP
    exact (Nat.Prime.coprime_iff_not_dvd P).mp C V
  have S : a.primeFactors={p} := Nat.primeFactors_prime_pow dt P
  have R : n.primeFactors.card=b.primeFactors.card+1 := by
    rw [←PN,CP.primeFactors_mul,S,Finset.singleton_union,Finset.card_insert_of_notMem pd]
  exact ⟨a,b,A,CP,PN.symm,R⟩

private theorem factor_count_pos (n : ℕ) (h : 0 < n.primeFactors.card) : 1 < n :=
  Nat.nonempty_primeFactors.mp (Finset.card_pos.mp h)

theorem defect_at_least_four_distinct_primes (n : ℕ) (h : 4 ≤ n.primeFactors.card) :
    144*(n:ℤ) ≤ (defect n-2)^2 := by
  obtain ⟨a,k,A,C,N,K⟩ := extract_coprime_prime_power n (factor_count_pos n (by omega))
  obtain ⟨b,l,B,F,M,L⟩ := extract_coprime_prime_power k (factor_count_pos k (by omega))
  obtain ⟨c,d,H,G,Q,R⟩ := extract_coprime_prime_power l (factor_count_pos l (by omega))
  have C' : a.Coprime (b*l) := M ▸ C
  have AB : a.Coprime b := (Nat.coprime_mul_iff_right.mp C').1
  have AL : a.Coprime l := (Nat.coprime_mul_iff_right.mp C').2
  have T : (a*b).Coprime (c*d) := Q ▸ Nat.coprime_mul_iff_left.mpr ⟨AL,F⟩
  have J := (defect_four_coprime_blocks a b c d A B H (factor_count_pos d (by omega)) AB G T).2
  rw [N,M,Q,←Nat.mul_assoc]
  push_cast
  nlinarith only [J]


-- GlobalDeficitPair
theorem extract_specified_prime_power (n p : ℕ) (hp : p∈n.primeFactors) :
    ∃ k b : ℕ, n=p^(k+1)*b ∧ (p^(k+1)).Coprime b ∧
      n.primeFactors={p}∪b.primeFactors := by
  have P := Nat.prime_of_mem_primeFactors hp
  have HN : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have D := P.factorization_pos_of_dvd HN (Nat.dvd_of_mem_primeFactors hp)
  let t := n.factorization p
  let a := p^t
  let b := n/a
  have dt : t ≠ 0 := by dsimp [t]; omega
  have AD : a∣n := Nat.ordProj_dvd n p
  have PN : a*b=n := Nat.mul_div_cancel' AD
  have CP : a.Coprime b := by
    change (p^t).Coprime b
    rw [Nat.coprime_pow_left_iff (by omega : 0 < t),Nat.Prime.coprime_iff_not_dvd P]
    change ¬p∣n/a
    rw [Nat.dvd_div_iff_mul_dvd AD,←Nat.pow_succ]
    exact Nat.pow_succ_factorization_not_dvd HN P
  have S : a.primeFactors={p} := Nat.primeFactors_prime_pow dt P
  have R : n.primeFactors={p}∪b.primeFactors := by rw [←PN,CP.primeFactors_mul,S]
  have K : t-1+1=t := by omega
  exact ⟨t-1,b,by rw [K]; exact PN.symm,by rw [K]; exact CP,R⟩

theorem lower_prime_power_weight (p k : ℕ) (hp : p.Prime) :
    lowerDefect (p^(k+1))=(p:ℤ)^k := by
  unfold lowerDefect
  rw [Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  rw [pow_succ]
  ring

theorem upper_prime_power_weight (p k : ℕ) (hp : p.Prime) :
    (p:ℤ)^k ≤ upperDefect (p^(k+1)) := by
  have H := (small_defect_classification (p^(k+1))).1
  have L := lower_prime_power_weight p k hp
  unfold upperDefect lowerDefect defect at *
  linarith only [H,L]

theorem defect_monotone_coprime_factor (a b : ℕ) (h : a.Coprime b)
    (ha : 1 < a) (hb : 0 < b) : (b:ℤ)*defect a ≤ defect (a*b) := by
  by_cases hb1 : b=1
  · simp [hb1]
  · have hb2 : 1 < b := by omega
    have X := mul_nonneg (upper_pos a ha).le (upper_pos b hb2).le
    have Y := mul_nonneg (lower_pos a ha).le (lower_pos b hb2).le
    have B := mul_nonneg (by positivity : 0 ≤ (a:ℤ)) (small_defect_classification b).1
    have F := defect_coprime a b h
    linarith only [X,Y,B,F]

theorem defect_prime_power_pair (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : (p^(k+1)).Coprime (q^(l+1))) :
    2*(p:ℤ)^k*(q:ℤ)^l ≤ defect (p^(k+1)*q^(l+1)) := by
  have U1 := upper_prime_power_weight p k hp
  have U2 := upper_prime_power_weight q l hq
  have U := mul_le_mul U1 U2 (by positivity : (0:ℤ) ≤ (q:ℤ)^l)
    (le_trans (by positivity : 0 ≤ (p:ℤ)^k) U1)
  have A := mul_nonneg (by positivity : (0:ℤ) ≤ ((p^(k+1):ℕ):ℤ))
    (small_defect_classification (q^(l+1))).1
  have B := mul_nonneg (by positivity : (0:ℤ) ≤ ((q^(l+1):ℕ):ℤ))
    (small_defect_classification (p^(k+1))).1
  have T := defect_coprime (p^(k+1)) (q^(l+1)) h
  rw [lower_prime_power_weight p k hp,lower_prime_power_weight q l hq] at T
  linarith only [T,U,A,B]

theorem defect_pair_of_distinct_divisors (n p q : ℕ)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (hne : p ≠ q) :
    2*(n:ℤ) ≤ (p:ℤ)*q*defect n := by
  have P := Nat.prime_of_mem_primeFactors hp
  have Q := Nat.prime_of_mem_primeFactors hq
  obtain ⟨k,b,N,H,S⟩ := extract_specified_prime_power n p hp
  have qb : q∈b.primeFactors := by
    rw [S,Finset.mem_union,Finset.mem_singleton] at hq
    exact hq.resolve_left hne.symm
  obtain ⟨l,c,B,C,_⟩ := extract_specified_prime_power b q qb
  have H' : (p^(k+1)).Coprime (q^(l+1)*c) := B ▸ H
  have F := (Nat.coprime_mul_iff_right.mp H')
  have G : (p^(k+1)*q^(l+1)).Coprime c := Nat.coprime_mul_iff_left.mpr ⟨F.2,C⟩
  have A : 1 < p^(k+1) := P.one_lt.trans_le (le_self_pow P.one_lt.le (by omega))
  have D : 1 < q^(l+1) := Q.one_lt.trans_le (le_self_pow Q.one_lt.le (by omega))
  have T : 1 < p^(k+1)*q^(l+1) := by
    have M := Nat.mul_le_mul (show 2 ≤ p^(k+1) by omega) (show 2 ≤ q^(l+1) by omega)
    omega
  have cn : 0 < c := by
    by_contra! h
    have E : c=0 := by omega
    simp [E,B] at qb
  have U := defect_prime_power_pair p q k l P Q F.1
  have V := defect_monotone_coprime_factor _ c G T cn
  have W := mul_le_mul_of_nonneg_left U (by positivity : 0 ≤ (c:ℤ))
  have J : (c:ℤ)*(2*(p:ℤ)^k*(q:ℤ)^l) ≤ defect n := by
    rw [N,B,←Nat.mul_assoc]
    exact le_trans W V
  have Z := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ (p:ℤ)*(q:ℤ))
  rw [N,B]
  push_cast
  rw [pow_succ,pow_succ]
  rw [N,B] at Z
  nlinarith only [Z]

theorem defect_prime_square_times_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : defect (p^2*q)=(q:ℤ)+2*p+1 := by
  have H := (Nat.coprime_primes hp hq).mpr hne
  have C : (p^2).Coprime q := (Nat.coprime_pow_left_iff (by decide : 0 < (2:ℕ)) p q).mpr H
  have U := defect_prime_pow p 1 hp
  have V := defect_prime_pow q 0 hq
  have P := lower_prime_power_weight p 1 hp
  have Q := lower_prime_power_weight q 0 hq
  norm_num at U V P Q
  have X : upperDefect (p^2)=(p:ℤ)+1 := by
    unfold defect lowerDefect upperDefect at *
    linarith only [U,P]
  have Y : upperDefect q=1 := by
    unfold defect lowerDefect upperDefect at *
    linarith only [V,Q]
  have J := defect_coprime (p^2) q C
  rw [U,V,P,Q,X,Y] at J
  linarith only [J]


-- GlobalDeficitPairMoment
theorem upper_nonneg (n : ℕ) : 0 ≤ upperDefect n := by
  by_cases H : 1 < n
  · exact (upper_pos n H).le
  · have F : n=0 ∨ n=1 := by omega
    rcases F with rfl|rfl <;> norm_num [upperDefect,sg]

theorem lower_nonneg (n : ℕ) : 0 ≤ lowerDefect n := by
  have H : (n.totient:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.totient_le n
  unfold lowerDefect
  omega

theorem upper_ge_lower (n : ℕ) : lowerDefect n ≤ upperDefect n := by
  have H := (small_defect_classification n).1
  unfold lowerDefect upperDefect defect at *
  linarith only [H]


-- GlobalDeficitSquarefreeEightGrowth
theorem squarefree_prime_blocks_four_four (n : ℕ) (F : Squarefree n)
    (H : 8 ≤ n.primeFactors.card) :
    ∃ a b : ℕ, n=a*b ∧ a.Coprime b ∧ 4 ≤ a.primeFactors.card ∧ 4 ≤ b.primeFactors.card := by
  obtain ⟨s,S,C⟩ := Finset.exists_subset_card_eq (show 4 ≤ n.primeFactors.card by omega)
  let t := n.primeFactors \ s
  let a := ∏ p ∈ s,p
  let b := ∏ p ∈ t,p
  have P (p : ℕ) (h : p∈s) : p.Prime := Nat.prime_of_mem_primeFactors (S h)
  have Q (p : ℕ) (h : p∈t) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
  have A : a.primeFactors=s := Nat.primeFactors_prod P
  have B : b.primeFactors=t := Nat.primeFactors_prod Q
  have A0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (P p h).ne_zero)
  have B0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (Q p h).ne_zero)
  have CP : a.Coprime b := by
    rw [←Nat.disjoint_primeFactors A0 B0,A,B]
    exact Finset.disjoint_sdiff
  have G : n=a*b := by
    have H' := Finset.prod_sdiff (f:=fun p : ℕ => p) S
    change b*a=∏ p ∈ n.primeFactors,p at H'
    rw [Nat.prod_primeFactors_of_squarefree F,mul_comm] at H'
    exact H'.symm
  have T : t.card=n.primeFactors.card-s.card := Finset.card_sdiff_of_subset S
  exact ⟨a,b,G,CP,by rw [A,C],by rw [B,T]; omega⟩

private theorem four_card_defect_nonnegative_shift_SquarefreeEightGrowth (a : ℕ) (H : 4 ≤ a.primeFactors.card) :
    0 ≤ defect a-2 := by
  have A := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega : 0 < a.primeFactors.card))
  obtain ⟨u,v,U,C,P,W⟩ := extract_coprime_prime_power a A
  have V := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega : 0 < v.primeFactors.card))
  have D := (coprime_defect_components u v U V C).2.2
  rw [P]
  omega

theorem eight_distinct_squarefree_defect_growth (n : ℕ) (F : Squarefree n)
    (H : 8 ≤ n.primeFactors.card) : 331776*(n:ℤ)^3 ≤ defect n^4 := by
  obtain ⟨a,b,rfl,CP,A,B⟩ := squarefree_prime_blocks_four_four n F H
  let U := (b:ℤ)*(defect a-2)
  let V := (a:ℤ)*(defect b-2)
  have U0 : 0 ≤ U := mul_nonneg (by positivity) (four_card_defect_nonnegative_shift_SquarefreeEightGrowth a A)
  have V0 : 0 ≤ V := mul_nonneg (by positivity) (four_card_defect_nonnegative_shift_SquarefreeEightGrowth b B)
  have X := defect_at_least_four_distinct_primes a A
  have Y := defect_at_least_four_distinct_primes b B
  have DD := defect_coprime a b CP
  have DD' : U+V ≤ defect (a*b) := by
    dsimp [U,V]
    have G := mul_nonneg (upper_nonneg a) (upper_nonneg b)
    have J := mul_nonneg (lower_nonneg a) (lower_nonneg b)
    have A0 : (0:ℤ) ≤ a := by positivity
    have B0 : (0:ℤ) ≤ b := by positivity
    linarith only [DD,G,J,A0,B0]
  have AM : 4*(U*V) ≤ (U+V)^2 := by nlinarith only [sq_nonneg (U-V)]
  have AZ : (0:ℤ) ≤ 144*(a:ℤ) := by positivity
  have Z := mul_le_mul X Y (by positivity : 0 ≤ 144*(b:ℤ)) (sq_nonneg (defect a-2))
  have W := mul_le_mul_of_nonneg_left Z (show (0:ℤ) ≤ ((a:ℤ)*(b:ℤ))^2 by positivity)
  have H1 := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 4*(U*V)) AM 2
  have H2 := pow_le_pow_left₀ (by positivity : 0 ≤ U+V) DD' 4
  push_cast
  have HW : 331776*((a:ℤ)*(b:ℤ))^3 ≤ (4*(U*V))^2 := by
    have L := mul_le_mul_of_nonneg_left W (show (0:ℤ) ≤ 16 by decide)
    dsimp [U,V]
    nlinarith only [L]
  have H1' : (4*(U*V))^2 ≤ (U+V)^4 := by simpa only [←pow_mul] using H1
  exact HW.trans (H1'.trans H2)


-- GlobalDeficitTwiceOddCore
theorem sigma_mod_two_odd_power (p k : ℕ) (hp : p%2=1) :
    (∑ j ∈ Finset.range k,p^j)%2=k%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,hp,one_pow]
    omega

theorem odd_core_odd_sigma_is_square (n : ℕ) (hn : n%2=1) (hs : sg n%2=1) :
    ∃ t : ℕ, n=t^2 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨1,by norm_num⟩
  | prime_pow_mul a p k hp ha hk ih =>
    have C : (p^k).Coprime a := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < k),Nat.Prime.coprime_iff_not_dvd hp]
      exact ha
    have M := Nat.mul_mod (p^k) a 2
    have AP : a%2=1 := by
      by_contra H
      have E : a%2=0 := by omega
      simp [E,hn] at M
    have PP : p%2=1 := by
      by_contra H
      have E : p%2=0 := by omega
      rw [Nat.pow_mod,E,zero_pow (by omega : k ≠ 0)] at M
      simp [hn] at M
    have E : sg (p^k*a)=sg (p^k)*sg a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
    rw [E,Nat.mul_mod] at hs
    have HA : sg a%2=1 := by
      by_contra H
      have K : sg a%2=0 := by omega
      simp [K] at hs
    have HP : sg (p^k)%2=1 := by
      by_contra H
      have K : sg (p^k)%2=0 := by omega
      simp [K] at hs
    unfold sg at HP
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,sigma_mod_two_odd_power p (k+1) PP] at HP
    obtain ⟨t,ht⟩ := ih AP HA
    have K : k=2*(k/2) := by omega
    refine ⟨p^(k/2)*t,?_⟩
    rw [mul_pow,←pow_mul,←ht,show k/2*2=k by omega]

theorem square_mod_eight_odd (t : ℕ) (h : (t^2)%2=1) : (t^2)%8=1 := by
  have E := Nat.mod_mod_of_dvd t (show 2∣8 by decide)
  rw [Nat.pow_mod] at h ⊢
  have B : t%8 < 8 := Nat.mod_lt _ (by decide)
  generalize he : t%8=r at E B ⊢
  interval_cases r <;> norm_num at E ⊢
  all_goals rw [←E] at h; norm_num at h

theorem twice_odd_exact_core_shifts (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) :
    b=a+6 ∧ b.totient=a.totient+12 ∧ sg b=sg a+4 := by
  have A : Nat.Coprime 2 a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (by intro h; have := Nat.mod_eq_zero_of_dvd h; omega)
  have B : Nat.Coprime 2 b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (by intro h; have := Nat.mod_eq_zero_of_dvd h; omega)
  rw [Nat.totient_mul A,Nat.totient_mul B] at hPhi
  norm_num [Nat.totient_prime Nat.prime_two] at hPhi
  have S (x : ℕ) (c : Nat.Coprime 2 x) : sg (2*x)=3*sg x := by
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c]
    have T := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at T
    rw [T]
  rw [S a A,S b B] at hSig
  exact ⟨by omega,hPhi,by omega⟩

theorem twice_odd_core_sigma_even (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) : sg a%2=0 ∧ sg b%2=0 := by
  obtain ⟨D,P,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  by_contra! h
  have A : sg a%2=1 := by omega
  have B : sg b%2=1 := by omega
  obtain ⟨x,hx⟩ := odd_core_odd_sigma_is_square a ha A
  obtain ⟨y,hy⟩ := odd_core_odd_sigma_is_square b hb B
  rw [hx] at ha
  rw [hy] at hb
  have E := square_mod_eight_odd x ha
  have F := square_mod_eight_odd y hb
  rw [←hx] at E
  rw [←hy] at F
  omega

theorem twice_odd_core_defect_jump (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) : defect b=defect a+4 := by
  obtain ⟨D,P,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  unfold defect
  omega

theorem twice_odd_larger_core_not_two_primes (a b p q : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hp : p.Prime) (hq : q.Prime) : b ≠ p*q := by
  intro E
  have B := twice_odd_core_defect_jump a b ha hb hN hPhi hSig
  have A := (small_defect_classification a).1
  by_cases H : p=q
  · subst q
    rw [E,←pow_two,show (2:ℕ)=1+1 by decide,defect_prime_pow p 1 hp] at B
    norm_num at B
    omega
  · obtain ⟨P,Q⟩ := And.intro ((Nat.coprime_primes hp hq).mpr H) hq
    have X := defect_coprime p q P
    have Z (r : ℕ) (hr : r.Prime) :
        defect r=0 ∧ upperDefect r=1 ∧ lowerDefect r=1 := by
      have S : sg r=r+1 := by
        simpa [sg,pow_one,Finset.sum_range_succ,Nat.add_comm] using
          (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hr)
      rw [defect,upperDefect,lowerDefect,S,Nat.totient_prime hr]
      have R := hr.one_lt.le
      push_cast [Nat.cast_sub R]
      exact ⟨by ring,by ring,by ring⟩
    obtain ⟨D1,U1,L1⟩ := Z p hp
    obtain ⟨D2,U2,L2⟩ := Z q hq
    rw [D1,U1,L1,D2,U2,L2] at X
    norm_num at X
    rw [E,X] at B
    omega


-- GlobalDeficitSigmaTwoWeight
private def oddExponentWeight (p e : ℕ) : ℕ :=
  if e%2=0 then 0 else if p%4=3 then 2 else 1

private def sigmaTwoWeight (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, oddExponentWeight p (n.factorization p)

private theorem four_dvd_even_geom (p k : ℕ) (h : p%4=3) :
    4 ∣ ∑ j ∈ Finset.range (2*k),p^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have K : 4∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have E : p^(2*k)+p^(2*k+1)=p^(2*k)*(p+1) := by rw [pow_succ,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    rw [Nat.add_assoc,E]
    exact Nat.dvd_add ih (dvd_mul_of_dvd_right K _)

theorem weighted_two_divides_sigma_prime_pow (p e : ℕ) (hp : p.Prime) (ho : p%2=1) :
    2^oddExponentWeight p e ∣ sg (p^e) := by
  rw [oddExponentWeight]
  split_ifs with h h4
  · simp
  · unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      show e+1=2*((e+1)/2) by omega]
    exact four_dvd_even_geom _ _ h4
  · unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,pow_one]
    exact Nat.dvd_of_mod_eq_zero (by rw [sigma_mod_two_odd_power _ _ ho]; omega)

theorem two_pow_weight_dvd_sigma (n : ℕ) (hn : n%2=1) :
    2^sigmaTwoWeight n ∣ sg n := by
  have HN : n ≠ 0 := by omega
  unfold sg
  have E := Nat.multiplicative_factorization (ArithmeticFunction.sigma 1)
    (fun {_ _} h=>ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h) (by simp) HN
  rw [E]
  unfold sigmaTwoWeight
  rw [← Finset.prod_pow_eq_pow_sum]
  change _ ∣ ∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1) (p^(n.factorization p))
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have D := Nat.dvd_of_mem_primeFactors hp
  have P : p%2=1 := by
    by_contra W
    have V : p%2=0 := by omega
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
    omega
  exact weighted_two_divides_sigma_prime_pow p _ (Nat.prime_of_mem_primeFactors hp) P

theorem sigma_mod_eight_four_weight_bound (n : ℕ) (hn : n%2=1) (hs : sg n%8=4) :
    sigmaTwoWeight n ≤ 2 := by
  by_contra! h
  have A : 8 ∣ 2^sigmaTwoWeight n := pow_dvd_pow 2 (show 3 ≤ sigmaTwoWeight n by omega)
  have := Nat.mod_eq_zero_of_dvd (A.trans (two_pow_weight_dvd_sigma n hn))
  omega

private theorem prod_is_one_mod_four (s : Finset ℕ) (f : ℕ→ℕ)
    (h : ∀ i∈s, f i%4=1) : (∏ i ∈ s,f i)%4=1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self _ _),
      ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))]

theorem mod_four_three_has_special_prime (n : ℕ) (hn : n%4=3) :
    ∃ p∈n.primeFactors, p%4=3 ∧ n.factorization p%2=1 := by
  by_contra! h
  have HN : n ≠ 0 := by omega
  have E := Nat.prod_primeFactors_pow_factorization HN
  have P : (∏ p ∈ n.primeFactors,p^(n.factorization p))%4=1 := by
    apply prod_is_one_mod_four
    intro p hp
    have D := Nat.dvd_of_mem_primeFactors hp
    have O : p%2=1 := by
      by_contra J
      have W : p%2=0 := by omega
      have F := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero W).trans D)
      omega
    by_cases J : p%4=1
    · rw [Nat.pow_mod,J,one_pow]; decide
    · have R : p%4=3 := by omega
      have V : n.factorization p%2=0 := by have := h p hp R; omega
      have T : n.factorization p=2*(n.factorization p/2) := by omega
      nth_rw 1 [T]
      rw [pow_mul,Nat.pow_mod,show p^2%4=1 by rw [Nat.pow_mod,R],one_pow]; decide
  rw [←E] at P
  omega

theorem sigma_mod_four_zero_of_self_mod_four_three (n : ℕ) (hn : n%4=3) : sg n%4=0 := by
  obtain ⟨p,hp,H1,H2⟩ := mod_four_three_has_special_prime n hn
  have W : oddExponentWeight p (n.factorization p)=2 := by simp [oddExponentWeight,H1,H2]
  have C : 2 ≤ sigmaTwoWeight n := by
    rw [← W]
    unfold sigmaTwoWeight
    exact Finset.single_le_sum (fun i _=>Nat.zero_le (oddExponentWeight i (n.factorization i))) hp
  have D : 4∣2^sigmaTwoWeight n := pow_dvd_pow 2 C
  exact Nat.mod_eq_zero_of_dvd (D.trans (two_pow_weight_dvd_sigma n (by omega)))

theorem twice_odd_weight_obstruction (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) :
    (sg a%8=4 ∧ sigmaTwoWeight a ≤ 2 ∧ sg b%8=0) ∨
    (sg b%8=4 ∧ sigmaTwoWeight b ≤ 2 ∧ sg a%8=0) := by
  obtain ⟨N,_,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have E : sg a%4=0 := by
    by_cases H : a%4=3
    · exact sigma_mod_four_zero_of_self_mod_four_three a H
    · have J := sigma_mod_four_zero_of_self_mod_four_three b (by omega)
      omega
  by_cases H : sg a%8=4
  · exact Or.inl ⟨H,sigma_mod_eight_four_weight_bound a ha H,by omega⟩
  · have J : sg b%8=4 := by omega
    exact Or.inr ⟨J,sigma_mod_eight_four_weight_bound b hb J,by omega⟩


-- GlobalDeficitCrossCofactor
theorem sigma_dvd_unitary (a b n : ℕ) (h : n=a*b) (hc : a.Coprime b) : sg a ∣ sg n := by
  unfold sg
  rw [h,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
  exact dvd_mul_right _ _


-- GlobalDeficitSigmaSeven
theorem sigma_four_three_unique_odd_prime (n : ℕ) (hn : n%4=3) (hs : sg n%8=4) :
    ∃ p∈n.primeFactors, p%4=3 ∧ n.factorization p%2=1 ∧
      ∀ q∈n.primeFactors, q ≠ p → n.factorization q%2=0 := by
  obtain ⟨p,hp,H1,H2⟩ := mod_four_three_has_special_prime n hn
  have B := sigma_mod_eight_four_weight_bound n (by omega) hs
  have W : oddExponentWeight p (n.factorization p)=2 := by simp [oddExponentWeight,H1,H2]
  refine ⟨p,hp,H1,H2,?_⟩
  intro q hq hne
  by_contra H
  have Q : 1 ≤ oddExponentWeight q (n.factorization q) := by
    unfold oddExponentWeight
    split_ifs with X <;> omega
  have K : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have L := Finset.sum_le_sum_of_subset_of_nonneg K
    (f:=fun r => oddExponentWeight r (n.factorization r)) (fun _ _ _=>Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne.symm),Finset.sum_singleton,W] at L
  unfold sigmaTwoWeight at B
  omega

private theorem eight_dvd_even_geom (p k : ℕ) (h : p%8=7) :
    8 ∣ ∑ j ∈ Finset.range (2*k),p^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have K : 8∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [Nat.add_assoc,show p^(2*k)+p^(2*k+1)=p^(2*k)*(p+1) by rw [pow_succ,Nat.mul_add,Nat.mul_one,Nat.add_comm]]
    exact Nat.dvd_add ih (dvd_mul_of_dvd_right K _)

theorem full_prime_power_unitary (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) :
    ∃ t, n=p^(n.factorization p)*t ∧ (p^(n.factorization p)).Coprime t := by
  have D := Nat.ordProj_dvd n p
  let e := n.factorization p
  refine ⟨n/p^e,(Nat.mul_div_cancel' D).symm,?_⟩
  by_cases E : e=0
  · have HZ : n.factorization p=0 := E
    rw [HZ,pow_zero]
    exact Nat.coprime_one_left _
  · rw [Nat.coprime_pow_left_iff (by omega : 0 < e),Nat.Prime.coprime_iff_not_dvd hp,
      Nat.dvd_div_iff_mul_dvd D,←Nat.pow_succ]
    exact Nat.pow_succ_factorization_not_dvd hn hp

theorem sigma_four_forbids_odd_exponent_seven (n p : ℕ) (hn : n ≠ 0)
    (hp : p.Prime) (hs : sg n%8=4) (hE : n.factorization p%2=1) : p%8 ≠ 7 := by
  intro h7
  obtain ⟨t,E,C⟩ := full_prime_power_unitary n p hn hp
  have F : 8∣sg (p^(n.factorization p)) := by
    unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      show n.factorization p+1=2*((n.factorization p+1)/2) by omega]
    exact eight_dvd_even_geom _ _ h7
  have H := Nat.mod_eq_zero_of_dvd (F.trans (sigma_dvd_unitary _ _ _ E C))
  omega


-- GlobalDeficitSigmaCoreExact
private theorem eight_dvd_four_geom (p k : ℕ) (h : p%4=3) :
    8 ∣ ∑ j ∈ Finset.range (4*k),p^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4*(k+1)=4*k+1+1+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ]
    have K4 : 4∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have K2 : 2∣p^2+1 := Nat.dvd_of_mod_eq_zero (by
      have W : p%2=1 := by omega
      rw [Nat.add_mod,Nat.pow_mod,W])
    have K : 8∣(p+1)*(p^2+1) := Nat.mul_dvd_mul K4 K2
    have E : p^(4*k)+p^(4*k+1)+p^(4*k+1+1)+p^(4*k+1+1+1)=p^(4*k)*((p+1)*(p^2+1)) := by
      rw [pow_succ p (4*k+1+1),pow_succ p (4*k+1),pow_succ p (4*k)]
      ring
    rw [show (∑ x ∈ Finset.range (4*k),p^x)+p^(4*k)+p^(4*k+1)+p^(4*k+1+1)+p^(4*k+1+1+1) = (∑ x ∈ Finset.range (4*k),p^x)
      +(p^(4*k)+p^(4*k+1)+p^(4*k+1+1)+p^(4*k+1+1+1)) by ac_rfl,E]
    exact Nat.dvd_add ih (dvd_mul_of_dvd_right K _)

theorem exact_core_exponent_mod_four (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hP : p%4=3) (hOdd : n.factorization p%2=1) (hs : sg n%8=4) :
    n.factorization p%4=1 := by
  by_contra H
  have E : n.factorization p+1=4*((n.factorization p+1)/4) := by omega
  obtain ⟨t,A,C⟩ := full_prime_power_unitary n p hn hp
  have K : 8∣sg (p^(n.factorization p)) := by
    unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,E]
    exact eight_dvd_four_geom p _ hP
  have W := Nat.mod_eq_zero_of_dvd (K.trans (sigma_dvd_unitary _ _ _ A C))
  omega

theorem single_odd_prime_square_form (n p : ℕ) (hn : n ≠ 0) (hp : p∈n.primeFactors)
    (hOdd : n.factorization p%2=1)
    (hRest : ∀ q∈n.primeFactors, q ≠ p → n.factorization q%2=0) :
    ∃ t : ℕ, n=p*t^2 := by
  let s := n.primeFactors.erase p
  let v := ∏ q ∈ s,q^(n.factorization q/2)
  have E : (∏ q ∈ s, q^(n.factorization q))=v^2 := by
    dsimp [v]
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro q hq
    have Q := Finset.mem_erase.mp hq
    have V := hRest q Q.2 Q.1
    rw [←pow_mul,show n.factorization q/2*2=n.factorization q by omega]
  have F : p^(n.factorization p)=p*(p^(n.factorization p/2))^2 := by
    rw [←pow_mul,←pow_succ']
    congr 1
    omega
  refine ⟨p^(n.factorization p/2)*v,?_⟩
  have M := Nat.prod_primeFactors_pow_factorization hn
  rw [←Finset.prod_erase_mul _ _ hp] at M
  change n=(∏ q ∈ s,q^(n.factorization q))*p^(n.factorization p) at M
  nth_rw 1 [M]
  rw [E,F,mul_pow]
  ac_rfl

theorem sigma_four_three_exact_square_form (n : ℕ) (hn : n%4=3) (hs : sg n%8=4) :
    ∃ p u : ℕ, p.Prime ∧ p%8=3 ∧ n.factorization p%4=1 ∧ n=p*u^2 := by
  have N : n ≠ 0 := by omega
  obtain ⟨p,hp,H1,H2,Hrest⟩ := sigma_four_three_unique_odd_prime n hn hs
  have P := Nat.prime_of_mem_primeFactors hp
  have X := sigma_four_forbids_odd_exponent_seven n p N P hs H2
  obtain ⟨u,U⟩ := single_odd_prime_square_form n p N hp H2 Hrest
  exact ⟨p,u,P,by omega,exact_core_exponent_mod_four n p N P H1 H2 hs,U⟩


-- GlobalDeficitSigmaPhiExact
private theorem odd_power_mod_two (p j : ℕ) (h : p%2=1) : p^j%2=1 := by
  rw [Nat.pow_mod,h,one_pow]; rfl

private theorem totient_of_odd_power (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (h : p%2=1) : (p^j).totient%4=(p-1)%4 := by
  rw [Nat.totient_prime_pow hp hj]
  have E := odd_power_mod_two p (j-1) h
  have P := hp.two_le
  rw [Nat.mul_mod]
  have A : p^(j-1)%4=1 ∨ p^(j-1)%4=3 := by omega
  have B : (p-1)%4=0 ∨ (p-1)%4=2 := by omega
  rcases A with X|X <;> rcases B with Y|Y <;> rw [X,Y]

theorem odd_totient_two_exact_prime_power (n : ℕ) (hn : n%2=1) (ht : n.totient%4=2) :
    ∃ p j : ℕ, p.Prime ∧ p%4=3 ∧ 0 < j ∧ n=p^j := by
  have A : n ≠ 1 := by rintro rfl; simp at ht
  obtain ⟨p,hp,D⟩ := Nat.exists_prime_and_dvd A
  have N : n ≠ 0 := by omega
  have J := hp.factorization_pos_of_dvd N D
  obtain ⟨v,R,C⟩ := full_prime_power_unitary n p N hp
  have P : p%2=1 := by
    obtain ⟨z,rfl⟩ := D
    by_contra H
    have X : p%2=0 := by omega
    rw [Nat.mul_mod,X,zero_mul] at hn
    omega
  have V : v%2=1 := by
    have E := Nat.mul_mod (p^n.factorization p) v 2
    rw [←R,hn,odd_power_mod_two p _ P] at E
    omega
  have K := totient_of_odd_power p _ hp J P
  have E : n.totient=(p^n.factorization p).totient*v.totient := by
    conv_lhs => rw [R,Nat.totient_mul C]
  rw [E,Nat.mul_mod,K] at ht
  have F : (p-1)%4=0 ∨ (p-1)%4=2 := by have := hp.two_le; omega
  rcases F with F|F
  · rw [F,zero_mul] at ht; omega
  have W : v=1 := by
    by_contra H
    have T : 2 < v := by omega
    obtain ⟨z,Z⟩ := Nat.totient_even T
    rw [F,Z] at ht
    omega
  exact ⟨p,_,hp,by have := hp.two_le; omega,J,by simpa [W] using R⟩

theorem simultaneous_sparse_sigma_phi (n : ℕ) (hn : n%4=3) (hs : sg n%8=4)
    (ht : n.totient%8=4) :
    ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=3 ∧ q%4=3 ∧ 0 < j ∧
      n=p^(4*i+1)*q^(2*j) := by
  obtain ⟨p,hp,H1,H2,Hrest⟩ := sigma_four_three_unique_odd_prime n hn hs
  have N : n ≠ 0 := by omega
  have P := Nat.prime_of_mem_primeFactors hp
  have J : 0 < n.factorization p := by omega
  have A := exact_core_exponent_mod_four n p N P H1 H2 hs
  have B := sigma_four_forbids_odd_exponent_seven n p N P hs H2
  obtain ⟨v,R,C⟩ := full_prime_power_unitary n p N P
  have PP : p%2=1 := by omega
  have V : v%2=1 := by
    have E := Nat.mul_mod (p^n.factorization p) v 2
    rw [←R,odd_power_mod_two p _ PP] at E
    omega
  have K := totient_of_odd_power p _ P J PP
  have K2 : (p^n.factorization p).totient%4=2 := by rw [K]; omega
  have W : v.totient%4=2 := by
    have E : n.totient=(p^n.factorization p).totient*v.totient := by
      conv_lhs => rw [R,Nat.totient_mul C]
    rw [E,Nat.mul_mod] at ht
    have X : (p^n.factorization p).totient%8=2 ∨ (p^n.factorization p).totient%8=6 := by omega
    rcases X with X|X <;> rw [X] at ht <;> omega
  obtain ⟨q,k,Q,Q4,Kpos,Kv⟩ := odd_totient_two_exact_prime_power v V W
  have D : p ≠ q := by
    intro E
    subst q
    have D1 : p∣p^n.factorization p := dvd_pow_self p (by omega)
    have D2 : p∣v := Kv ▸ dvd_pow_self p (by omega)
    exact P.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd D1 D2)
  have Qmem : q∈n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Q,?_,N⟩
    exact (show q∣v from Kv ▸ dvd_pow_self q (by omega)).trans (R ▸ dvd_mul_left v _)
  have Z := Hrest q Qmem D.symm
  have F : n.factorization q=k := by
    have E := Nat.factorization_mul_of_coprime C
    rw [Kv] at E
    have G := congrFun (congrArg DFunLike.coe E) q
    rw [←Kv,←R,Finsupp.add_apply,Nat.Prime.factorization_pow P,Kv,Nat.Prime.factorization_pow Q,
      Finsupp.single_eq_of_ne D.symm,Finsupp.single_eq_same,zero_add] at G
    exact G
  refine ⟨p,q,n.factorization p/4,k/2,P,Q,D,by omega,Q4,by omega,?_⟩
  rw [show 4*(n.factorization p/4)+1=n.factorization p by omega,
    show 2*(k/2)=k by omega,←Kv,←R]


-- GlobalDeficitSigmaCoreOne
private def oddExponentPrimes (n : ℕ) :=
  n.primeFactors.filter (fun p => n.factorization p%2=1)

theorem odd_core_sigma_four_no_special_prime (n : ℕ) (hn : n%4=1) (hs : sg n%8=4) :
    ∀ p∈oddExponentPrimes n, p%4=1 := by
  intro p h
  obtain ⟨hp,H2⟩ := Finset.mem_filter.mp h
  have P := Nat.prime_of_mem_primeFactors hp
  have N : n ≠ 0 := by omega
  have O (q : ℕ) (hq : q∈n.primeFactors) : q%2=1 := by
    by_contra J
    have V : q%2=0 := by omega
    have F := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans (Nat.dvd_of_mem_primeFactors hq))
    omega
  have PP := O p hp
  by_contra J
  have H1 : p%4=3 := by omega
  have B := sigma_mod_eight_four_weight_bound n (by omega) hs
  have W : oddExponentWeight p (n.factorization p)=2 := by simp [oddExponentWeight,H1,H2]
  have Hrest (q : ℕ) (hq : q∈n.primeFactors) (hne : q ≠ p) : n.factorization q%2=0 := by
    by_contra H
    have Q : 1 ≤ oddExponentWeight q (n.factorization q) := by
      unfold oddExponentWeight
      split_ifs with X <;> omega
    have K : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have L := Finset.sum_le_sum_of_subset_of_nonneg K
      (f:=fun r => oddExponentWeight r (n.factorization r)) (fun _ _ _=>Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hne.symm),Finset.sum_singleton,W] at L
    unfold sigmaTwoWeight at B
    omega
  obtain ⟨u,U⟩ := single_odd_prime_square_form n p N hp H2 Hrest
  have UO : u%2=1 := by
    have X : n%2=1 := by omega
    rw [U,Nat.mul_mod,PP,Nat.pow_mod] at X
    by_contra h
    have Y : u%2=0 := by omega
    rw [Y] at X
    contradiction
  have S : u^2%4=1 := by
    have A : u%4=1 ∨ u%4=3 := by omega
    rcases A with A|A <;> rw [Nat.pow_mod,A]
  have E := Nat.mul_mod p (u^2) 4
  rw [←U,hn,H1,S] at E
  contradiction

theorem odd_core_sigma_four_small_support (n : ℕ) (hn : n%4=1) (hs : sg n%8=4) :
    0 < (oddExponentPrimes n).card ∧ (oddExponentPrimes n).card ≤ 2 := by
  have H := odd_core_sigma_four_no_special_prime n hn hs
  have E : sigmaTwoWeight n=(oddExponentPrimes n).card := by
    unfold sigmaTwoWeight oddExponentPrimes
    have X : (∑ _p ∈ n.primeFactors.filter (fun p => n.factorization p%2=1), (1:ℕ)) = (n.primeFactors.filter (fun p => n.factorization p%2=1)).card := by simp
    rw [←X,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : n.factorization p%2=1
    · have X := H p (Finset.mem_filter.mpr ⟨hp,h⟩)
      simp [oddExponentWeight,h,X]
    · have Y : n.factorization p%2=0 := by omega
      simp [oddExponentWeight,Y]
  rw [←E]
  refine ⟨?_,sigma_mod_eight_four_weight_bound n (by omega) hs⟩
  by_contra! h
  have Z : (oddExponentPrimes n).card=0 := by omega
  have N : n ≠ 0 := by omega
  have M := Nat.multiplicative_factorization (ArithmeticFunction.sigma 1)
    (fun {_ _} h=>ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h) (by simp) N
  have P (p : ℕ) (hp : p∈n.primeFactors) : Odd (sg (p^n.factorization p)) := by
    have D := Nat.dvd_of_mem_primeFactors hp
    have O : p%2=1 := by
      by_contra J
      have V : p%2=0 := by omega
      have F := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
      omega
    have R : n.factorization p%2=0 := by
      by_contra J
      have L : p∈oddExponentPrimes n := Finset.mem_filter.mpr ⟨hp,by omega⟩
      rw [Finset.card_eq_zero.mp Z] at L
      exact Finset.notMem_empty p L
    unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),Nat.odd_iff,
      sigma_mod_two_odd_power _ _ O]
    omega
  have Q : Odd (sg n) := by
    unfold sg
    rw [M]
    change Odd (∏ p ∈ n.primeFactors, sg (p^n.factorization p))
    generalize n.primeFactors = s at P ⊢
    induction s using Finset.induction_on with
    | empty => simp
    | insert p t hp ih =>
      rw [Finset.prod_insert hp]
      exact (P p (Finset.mem_insert_self _ _)).mul (ih fun q hq => P q (Finset.mem_insert_of_mem hq))
  have X := Nat.odd_iff.mp Q
  omega


-- GlobalDeficitSigmaPhiPrimePower
theorem sigma_geom_mod_four_of_one (p e : ℕ) (h : p%4=1) :
    (∑ j ∈ Finset.range e,p^j)%4=e%4 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,h,one_pow]
    omega


-- GlobalDeficitTwiceOddBothPowers
theorem twice_odd_cores_not_both_prime_powers
    (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpo : p%2=1) (hqo : q%2=1)
    (hN : 2*q^(j+1)=2*p^(i+1)+12)
    (hPhi : (2*q^(j+1)).totient=(2*p^(i+1)).totient+12)
    (hSig : sg (2*q^(j+1))=sg (2*p^(i+1))+12) : False := by
  have P (k : ℕ) : p^k%2=1 := by rw [Nat.pow_mod,hpo,one_pow]; rfl
  have Q (k : ℕ) : q^k%2=1 := by rw [Nat.pow_mod,hqo,one_pow]; rfl
  obtain ⟨N,T,_⟩ := twice_odd_exact_core_shifts _ _ (P _) (Q _) hN hPhi hSig
  have ⟨S1,S2⟩ := twice_odd_core_sigma_even _ _ (P _) (Q _) hN hPhi hSig
  unfold sg at S1 S2
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,sigma_mod_two_odd_power _ _ hpo] at S1
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,sigma_mod_two_odd_power _ _ hqo] at S2
  let A := p^i
  let B := q^j
  have PA : 0 < A := pow_pos hp.pos _
  have PB : 0 < B := pow_pos hq.pos _
  rw [pow_succ,pow_succ] at N
  change B*q=A*p+6 at N
  rw [Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hp] at T
  change B*(q-1)=A*(p-1)+12 at T
  have PE' : p-1+1=p := by have := hp.two_le; omega
  have QE' : q-1+1=q := by have := hq.two_le; omega
  have AN : A*p=A*(p-1)+A := by nth_rw 1 [←PE']; rw [Nat.mul_add,mul_one]
  have BN : B*q=B*(q-1)+B := by nth_rw 1 [←QE']; rw [Nat.mul_add,mul_one]
  have AB : A=B+6 := by omega
  have QP : p < q := by
    by_contra! R
    have H := Nat.mul_le_mul_left B R
    rw [AB,Nat.add_mul] at N
    omega
  have QP2 : p+2 ≤ q := by omega
  have BM := Nat.mul_le_mul_left B QP2
  rw [Nat.mul_add,Nat.mul_comm B 2] at BM
  rw [AB,Nat.add_mul] at N
  have Bound : 2*B ≤ 6*p+6 := by omega
  have jsmall : j < 2 := by
    by_contra! H
    have L : q^2 ≤ B := Nat.pow_le_pow_right hq.pos H
    have G : 3 ≤ p := by have := hp.two_le; omega
    nlinarith [Nat.mul_le_mul_right q QP2,Nat.mul_le_mul_left (p+2) QP2]
  have J0 : j=0 := by omega
  have H : A=7 := by
    have B1 : B=1 := by simp [B,J0]
    omega
  have I0 : i ≠ 0 := by
    intro I
    simp [A,I] at H
  have D : p∣7 := H ▸ dvd_pow_self p I0
  have E := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd p D
  have E7 : p=7 := by have := hp.two_le; omega
  have hiTwo : 2 ≤ i := by omega
  have L := Nat.pow_le_pow_right hp.pos hiTwo
  change p^2 ≤ A at L
  rw [E7,H] at L
  contradiction


-- GlobalDeficitTwiceOddLowBand
private def passesSmallOddCore (a : ℕ) : Prop :=
  a%2=1 ∧ (a+6).totient=a.totient+12 ∧ sg (a+6)=sg a+4 ∧ defect a ≤ 3

private instance (a : ℕ) : Decidable (passesSmallOddCore a) := by unfold passesSmallOddCore; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_core_table : ∀ i : Fin 169, ¬passesSmallOddCore (2*i.val+1) := by decide

theorem twice_odd_lower_core_defect_at_least_four (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) : 4 ≤ defect a := by
  by_contra! L
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have E := twice_odd_core_defect_jump a b ha hb hN hPhi hSig
  have Z := (small_defect_classification a).1
  have U : 4 ≤ defect b := by omega
  have V : defect b ≤ 7 := by omega
  have P := large_defect_cubic_bound b (by omega)
  have W := pow_le_pow_left₀ (show 0 ≤ defect b by omega) V 3
  norm_num at W
  let i : Fin 169 := ⟨a/2, by omega⟩
  have F : 2*i.val+1=a := by dsimp [i]; omega
  apply small_core_table i
  rw [F]
  rw [N] at T S
  exact ⟨ha,T,S,by omega⟩

theorem twice_odd_smaller_core_not_two_primes (a b p q : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hp : p.Prime) (hq : q.Prime) : a ≠ p*q := by
  intro E
  have B := twice_odd_lower_core_defect_at_least_four a b ha hb hN hPhi hSig
  by_cases H : p=q
  · subst q
    rw [E,←pow_two,show (2:ℕ)=1+1 by decide,defect_prime_pow p 1 hp] at B
    norm_num at B
  · obtain ⟨P,Q⟩ := And.intro ((Nat.coprime_primes hp hq).mpr H) hq
    have X := defect_coprime p q P
    have Z (r : ℕ) (hr : r.Prime) :
        defect r=0 ∧ upperDefect r=1 ∧ lowerDefect r=1 := by
      have S : sg r=r+1 := by
        simpa [sg,pow_one,Finset.sum_range_succ,Nat.add_comm] using
          (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hr)
      rw [defect,upperDefect,lowerDefect,S,Nat.totient_prime hr]
      have R := hr.one_lt.le
      push_cast [Nat.cast_sub R]
      exact ⟨by ring,by ring,by ring⟩
    obtain ⟨D1,U1,L1⟩ := Z p hp
    obtain ⟨D2,U2,L2⟩ := Z q hq
    rw [D1,U1,L1,D2,U2,L2] at X
    norm_num at X
    rw [E,X] at B
    omega


-- GlobalDeficitSingletonMass
theorem lower_coprime (a b : ℕ) (h : a.Coprime b) :
    lowerDefect (a*b)=(a:ℤ)*lowerDefect b+b*lowerDefect a-
      lowerDefect a*lowerDefect b := by
  unfold lowerDefect
  rw [Nat.totient_mul h]
  push_cast
  ring


-- GlobalDeficitTwiceOddUpperCube
theorem twice_odd_upper_core_not_cube (a p : ℕ) (hp : p.Prime)
    (ha : a%2=1) (hb : p^3%2=1)
    (hN : 2*p^3=2*a+12) (hPhi : (2*p^3).totient=(2*a).totient+12)
    (hSig : sg (2*p^3)=sg (2*a)+12) : False := by
  obtain ⟨N,_,_⟩ := twice_odd_exact_core_shifts a (p^3) ha hb hN hPhi hSig
  have E := twice_odd_core_defect_jump a (p^3) ha hb hN hPhi hSig
  have CP : defect (p^3)=1+(p:ℤ) := by
    rw [show (3:ℕ)=2+1 by decide,defect_prime_pow p 2 hp]
    norm_num [Finset.sum_range_succ]
  have D : defect a=(p:ℤ)-3 := by omega
  have M := twice_odd_lower_core_defect_at_least_four a (p^3) ha hb hN hPhi hSig
  have B := large_defect_cubic_bound a (by omega)
  rw [D] at B
  have NQ : (p:ℤ)^3=(a:ℤ)+6 := by exact_mod_cast N
  have C : ((p:ℤ)-3)^3 ≤ ((p:ℤ)-1)^3 :=
    pow_le_pow_left₀ (by omega) (by omega) 3
  have F : (p:ℤ)^3-((p:ℤ)-1)^3 ≥ 7 := by
    have G := mul_nonneg (show 0 ≤ (p:ℤ)-2 by omega) (show 0 ≤ (p:ℤ)+1 by omega)
    nlinarith only [G]
  omega


-- GlobalDeficitTwiceOddEitherCube
theorem composite_unitary_defect_bound (n : ℕ) (hn : n ≠ 0)
    (hPow : ∀ p k : ℕ, p.Prime → n ≠ p^k)
    (hTwo : ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p*q) :
    27*(n:ℤ) ≤ 4*defect n^3 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp => exact (hPow p k hp rfl).elim
  | coprime a b ha hb h _ _ =>
    by_cases pa : a.Prime
    · by_cases pb : b.Prime
      · exact (hTwo a b pa pb rfl).elim
      · have Z := defect_coprime_composite_bound b a hb ha h.symm pb
        rw [mul_comm b a] at Z
        push_cast
        linarith only [Z]
    · have Z := defect_coprime_composite_bound a b ha hb h pa
      push_cast
      simpa only [mul_assoc] using Z

set_option maxRecDepth 20000 in
theorem twice_odd_lower_core_not_cube (b p : ℕ) (hp : p.Prime)
    (ha : p^3%2=1) (hb : b%2=1)
    (hN : 2*b=2*p^3+12) (hPhi : (2*b).totient=(2*p^3).totient+12)
    (hSig : sg (2*b)=sg (2*p^3)+12) : False := by
  obtain ⟨N,T,_⟩ := twice_odd_exact_core_shifts (p^3) b ha hb hN hPhi hSig
  have P : p%2=1 := by
    by_contra H
    have X : p%2=0 := by omega
    rw [Nat.pow_mod,X] at ha
    contradiction
  have P7 : 7 ≤ p := by
    by_contra! H
    have PL := hp.two_le
    have K : p=3 ∨ p=5 := by omega
    rcases K with rfl|rfl
    · have NN : b=33 := by omega
      exact (show ¬(33:ℕ).totient=(3^3:ℕ).totient+12 by decide) (NN ▸ T)
    · have NN : b=131 := by omega
      exact (show ¬(131:ℕ).totient=(5^3:ℕ).totient+12 by decide) (NN ▸ T)
  have BPow (q k : ℕ) (hq : q.Prime) : b ≠ q^k := by
    intro E
    have K : k ≠ 0 := by
      intro hk
      simp [hk] at E
      omega
    obtain ⟨j,J⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero K)
    rw [J,Nat.add_comm 1 j] at E
    have Q : q%2=1 := by
      rw [E,Nat.pow_mod] at hb
      by_contra H
      have X : q%2=0 := by omega
      rw [X,zero_pow (by omega : j+1 ≠ 0)] at hb
      contradiction
    rw [E] at hN hPhi hSig
    exact twice_odd_cores_not_both_prime_powers p q 2 j hp hq P Q hN hPhi hSig
  have BT := twice_odd_larger_core_not_two_primes (p^3) b
  have C := composite_unitary_defect_bound b (by omega) BPow
    (fun q r hq hr => BT q r ha hb hN hPhi hSig hq hr)
  have E := twice_odd_core_defect_jump (p^3) b ha hb hN hPhi hSig
  have CP : defect (p^3)=1+(p:ℤ) := by
    rw [show (3:ℕ)=2+1 by decide,defect_prime_pow p 2 hp]
    norm_num [Finset.sum_range_succ]
  have D : defect b=(p:ℤ)+5 := by omega
  rw [D] at C
  have NZ : (b:ℤ)=(p:ℤ)^3+6 := by exact_mod_cast N
  have PQ : (7:ℤ) ≤ p := by exact_mod_cast P7
  have M : (7*((p:ℤ)+5))^3 ≤ (12*(p:ℤ))^3 :=
    pow_le_pow_left₀ (by omega) (by omega) 3
  rw [mul_pow,mul_pow] at M
  norm_num at M
  have Pos : 0 ≤ (p:ℤ)^3 := by positivity
  linarith only [M,Pos,C,NZ]


-- GlobalDeficitTwiceOddPowerFactorBound
theorem divisor_prime_times_lower_defect (n r : ℕ) (hr : r∈n.primeFactors) :
    (n:ℤ) ≤ (r:ℤ)*lowerDefect n := by
  obtain ⟨k,c,E,C,_⟩ := extract_specified_prime_power n r hr
  have P := Nat.prime_of_mem_primeFactors hr
  have L := lower_coprime (r^(k+1)) c C
  have A := lower_prime_power_weight r k P
  have S := lower_nonneg c
  rw [A] at L
  have Q : 0 ≤ (r:ℤ)^k*((r:ℤ)-1)*lowerDefect c := by
    have W : (1:ℤ) ≤ r := by exact_mod_cast P.one_lt.le
    exact mul_nonneg (mul_nonneg (by positivity) (by omega)) S
  push_cast at L
  rw [E,L]
  push_cast
  rw [pow_succ]
  have R : 0 ≤ (r:ℤ) := by positivity
  nlinarith only [mul_nonneg R Q]

private theorem no_small_companion_prime (y p k r : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hr : r∈y.primeFactors) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : p+2 ≤ r := by
  have lo := lower_prime_power_weight p k hp
  have G := divisor_prime_times_lower_defect y r hr
  have D := Nat.dvd_of_mem_primeFactors hr
  have Rodd : r%2=1 := by
    by_contra H
    have V : r%2=0 := by omega
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
    omega
  by_contra! R
  have Rp : r ≤ p := by omega
  have I : ¬p∣6 := by
    intro W
    have L := Nat.le_of_dvd (by decide : 0 < 6) W
    have F : p=5 := by omega
    rw [F] at W
    exact (by decide : ¬5∣6) W
  have DP : p∣p^(k+1) := dvd_pow_self p (by omega)
  have PP : (5:ℤ) ≤ p := by exact_mod_cast p5
  have H0 : 0 ≤ lowerDefect y := lower_nonneg y
  have V : (p:ℤ)^2 ≤ (p:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  rcases h with ⟨N,T⟩|⟨N,T⟩
  · have L : lowerDefect y=(p:ℤ)^k-6 := by unfold lowerDefect at lo ⊢; omega
    have Y : (y:ℤ)=(p:ℤ)^k*p+6 := by rw [N,pow_succ]; push_cast; ring
    have X := mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ p by exact_mod_cast Rp) H0
    rw [L,Y] at G
    rw [L] at X
    nlinarith only [G,X,PP]
  · have Ne : r ≠ p := by
      intro E
      subst r
      exact I ((Nat.dvd_add_iff_right D).mpr (N ▸ DP))
    have L : lowerDefect y=(p:ℤ)^k+6 := by unfold lowerDefect at lo ⊢; omega
    have Y : (y:ℤ)+6=(p:ℤ)^k*p := by
      exact_mod_cast (show y+6=p^k*p by rw [←N,pow_succ])
    have Z : (r:ℤ) ≤ (p:ℤ)-2 := by
      have W : r+2 ≤ p := by omega
      have WZ : (r:ℤ)+2 ≤ p := by exact_mod_cast W
      omega
    have X := mul_le_mul_of_nonneg_right Z H0
    have F := mul_nonneg (show 0 ≤ (p:ℤ)-5 by omega) (show 0 ≤ (p:ℤ)+2 by omega)
    rw [L] at G X
    nlinarith only [G,X,Y,V,F]

theorem twice_odd_power_partner_prime_bound (y p k r : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hr : r∈y.primeFactors) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : p+2 ≤ r :=
  no_small_companion_prime y p k r hp p5 hk hr hy po h


-- GlobalDeficitTwiceOddPowerShape
private theorem phi_power_mod_four {p e : ℕ} (hp : p.Prime) (ho : p%2=1)
    (he : 0 < e) : (p^e).totient%4=(p-1)%4 := by
  rw [Nat.totient_prime_pow hp he, Nat.mul_mod]
  have E : p^(e-1)%2=1 := by rw [Nat.pow_mod,ho,one_pow]; rfl
  have P := hp.two_le
  have A : p^(e-1)%4=1 ∨ p^(e-1)%4=3 := by omega
  have B : (p-1)%4=0 ∨ (p-1)%4=2 := by omega
  rcases A with X|X <;> rcases B with Y|Y <;> rw [X,Y]

theorem twice_odd_prime_power_core_shape (a b p e : ℕ)
    (ha : a%2=1) (hb : b%2=1) (hp : p.Prime) (he : 0 < e)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hx : a=p^e ∨ b=p^e) :
    p%4=1 ∧ e%4=3 ∧ 7 ≤ e := by
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have W := twice_odd_weight_obstruction a b ha hb hN hPhi hSig
  have Sa : sg a%4=0 := by rcases W with L|R <;> omega
  have Sb : sg b%4=0 := by rcases W with L|R <;> omega
  have X : p^e%2=1 := by rcases hx with H|H <;> rw [←H] <;> assumption
  have ho : p%2=1 := by
    by_contra H
    have H0 : p%2=0 := by omega
    rw [Nat.pow_mod,H0,zero_pow (by omega : e ≠ 0)] at X
    omega
  have P : p%4=1 := by
    by_contra K
    have F := phi_power_mod_four hp ho he
    have hp2 := hp.two_le
    have U : (p^e).totient%4=2 := by omega
    rcases hx with L|R
    · have Ha : a.totient%4=2 := by simpa [L] using U
      obtain ⟨q,j,hq,hq4,hj,B⟩ := odd_totient_two_exact_prime_power b hb (by omega)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [L,B] at hN hPhi hSig
      exact twice_odd_cores_not_both_prime_powers p q i k hp hq ho (by omega) hN hPhi hSig
    · have Hb : b.totient%4=2 := by simpa [R] using U
      obtain ⟨q,j,hq,hq4,hj,A⟩ := odd_totient_two_exact_prime_power a ha (by omega)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [A,R] at hN hPhi hSig
      exact twice_odd_cores_not_both_prime_powers q p k i hq hp (by omega) ho hN hPhi hSig
  have C : sg (p^e)%4=0 := by rcases hx with H|H <;> rw [←H] <;> assumption
  unfold sg at C
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,sigma_geom_mod_four_of_one _ _ P] at C
  have E : e%4=3 := by omega
  refine ⟨P,E,?_⟩
  by_contra H
  have I : e=3 := by omega
  subst e
  rcases hx with L|R
  · rw [L] at hN hPhi hSig
    exact twice_odd_lower_core_not_cube b p hp X hb hN hPhi hSig
  · rw [R] at hN hPhi hSig
    exact twice_odd_upper_core_not_cube a p hp ha X hN hPhi hSig


-- GlobalDeficitTwiceOddPowerSquarefree
theorem power_partner_common_divisor_dvd_shift (y p k d : ℕ) (hp : p.Prime)
    (hy : d∣y) (ht : d∣y.totient)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : d∣6*(p+1) := by
  have P := hp.two_le
  have Z : p * (p^(k+1)).totient = (p-1)*p^(k+1) := by
    rw [Nat.totient_prime_pow_succ hp,pow_succ]
    ring
  have K : 6*(p-1)+6*(p+1)=p*12 := by
    have H : p-1+1=p := by omega
    omega
  have Dy := dvd_mul_of_dvd_right hy (p-1)
  have Dt := dvd_mul_of_dvd_right ht p
  rcases h with ⟨N,T⟩|⟨N,T⟩
  · have E : (p-1)*y+6*(p+1)=p*y.totient := by
      rw [T,N,Nat.mul_add p,Nat.mul_add (p-1),Z]
      omega
    have X : d ∣ (p-1)*y+6*(p+1) := by rw [E]; exact Dt
    have F := Nat.dvd_sub X Dy
    simpa using F
  · have E : p*y.totient+6*(p+1)=(p-1)*y := by
      have U : (p-1)*(y+6) = p*(y.totient+12) := by
        rw [←N,←T,Z]
      rw [Nat.mul_add,Nat.mul_add] at U
      omega
    have X : d ∣ p*y.totient+6*(p+1) := by rw [E]; exact Dy
    have F := Nat.dvd_sub X Dt
    simpa using F

theorem twice_odd_power_partner_squarefree (y p k : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : Squarefree y := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro r hr R
  have D : r∣y := (dvd_mul_right r r).trans R
  have Dr : r∈y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,D,by omega⟩
  have Q : p+2 ≤ r := twice_odd_power_partner_prime_bound y p k r hp p5 hk Dr hy po h
  have E : r∣y.totient := by
    have H := Nat.totient_dvd_of_dvd R
    rw [←pow_two,Nat.totient_prime_pow_succ hr,pow_one] at H
    exact (dvd_mul_right r _).trans H
  have F := power_partner_common_divisor_dvd_shift y p k r hp D E h
  rcases hr.dvd_mul.mp F with C|C
  · have := Nat.le_of_dvd (by decide : 0 < 6) C
    omega
  · have := Nat.le_of_dvd (by omega : 0 < p+1) C
    omega


-- GlobalDeficitTwiceOddLowerPowerClosed
private theorem telescoping_geom (p : ℤ) (k : ℕ) :
    (p-1)*(∑ j ∈ Finset.range k,p^j)=p^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem product_defect_prime_power (p k : ℕ) (hp : p.Prime) :
    productDefect (p^(k+1))=(p:ℤ)^k := by
  unfold productDefect sg
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  have H := telescoping_geom (p:ℤ) (k+1+1)
  rw [pow_succ (p:ℤ) (k+1),pow_succ (p:ℤ) k] at H
  rw [pow_succ (p:ℤ) k]
  nlinarith only [congrArg (fun x : ℤ => (p:ℤ)^k*x) H]

theorem product_defect_nonneg (n : ℕ) : 0 ≤ productDefect n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => norm_num [productDefect,sg]
  | prime_pow p k hp =>
    rcases k with _|k
    · norm_num [productDefect,sg]
    · rw [product_defect_prime_power p k hp]
      positivity
  | coprime a b _ _ h ha hb =>
    unfold productDefect sg at *
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,Nat.totient_mul h]
    push_cast
    have H := mul_le_mul (show (↑(ArithmeticFunction.sigma 1 a):ℤ)*a.totient ≤ (a:ℤ)^2 by omega)
      (show (↑(ArithmeticFunction.sigma 1 b):ℤ)*b.totient ≤ (b:ℤ)^2 by omega)
      (by positivity) (by positivity)
    nlinarith only [H]

theorem twice_odd_lower_core_not_prime_power (b p k : ℕ) (hp : p.Prime)
    (ha : p^(k+1)%2=1) (hb : b%2=1)
    (hN : 2*b=2*p^(k+1)+12)
    (hPhi : (2*b).totient=(2*p^(k+1)).totient+12)
    (hSig : sg (2*b)=sg (2*p^(k+1))+12) : False := by
  let a := p^(k+1)
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have NZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast N
  have TZ : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast T
  have SZ : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast S
  have H : productDefect b=productDefect a+12*(a:ℤ)-12*sg a-4*(a.totient:ℤ)-12 := by
    unfold productDefect
    rw [NZ,TZ,SZ]
    ring
  have Q : productDefect a=(p:ℤ)^k := product_defect_prime_power p k hp
  have L : lowerDefect a=(p:ℤ)^k := lower_prime_power_weight p k hp
  have U : (p:ℤ)^k ≤ upperDefect a := upper_prime_power_weight p k hp
  have D := product_defect_nonneg b
  unfold lowerDefect at L
  unfold upperDefect at U
  have E : 0 ≤ (a.totient:ℤ) := by positivity
  have X : 0 ≤ (p:ℤ)^k := by positivity
  linarith only [H,Q,L,U,D,E,X]


-- GlobalDeficitSquarefreeProductLower
theorem product_defect_prime_complement (r t : ℕ) (hr : r.Prime) (hc : r.Coprime t) :
    (t:ℤ)^2 ≤ productDefect (r*t) := by
  have B := product_defect_nonneg t
  have E := product_defect_prime_power r 0 hr
  norm_num [pow_one] at E
  unfold productDefect sg at B E ⊢
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc]
  push_cast
  have P : 0 ≤ (r:ℤ)^2-1 := by
    have H : (2:ℤ) ≤ r := by exact_mod_cast hr.two_le
    nlinarith only [H,sq_nonneg ((r:ℤ)-2)]
  have F := mul_nonneg P B
  have K : (↑(ArithmeticFunction.sigma 1 r):ℤ)*r.totient=(r:ℤ)^2-1 := by linarith only [E]
  rw [show (↑(ArithmeticFunction.sigma 1 r):ℤ)*(↑(ArithmeticFunction.sigma 1 t))*
      ((r.totient:ℤ)*t.totient) =
      ((↑(ArithmeticFunction.sigma 1 r):ℤ)*r.totient) *
      ((↑(ArithmeticFunction.sigma 1 t):ℤ)*t.totient) by ring,K]
  nlinarith only [F]

theorem squarefree_product_defect_at_least_min_prime_times
    (n : ℕ) (sf : Squarefree n) (H : 3 ≤ n.primeFactors.card) :
    (n.minFac:ℤ)*n ≤ productDefect n := by
  have H1 : n ≠ 1 := by
    intro N
    subst n
    simp at H
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime H1
  have D : r∣n := Nat.minFac_dvd n
  obtain ⟨t,A⟩ := D
  have SF : Squarefree (r*t) := A ▸ sf
  have C : r.Coprime t := Nat.coprime_of_squarefree_mul SF
  have ST : Squarefree t := sf.squarefree_of_dvd (A.symm ▸ dvd_mul_left t r)
  have htF : 2 ≤ t.primeFactors.card := by
    rw [A,C.primeFactors_mul,hr.primeFactors] at H
    have W := Finset.card_union_le ({r}:Finset ℕ) t.primeFactors
    simp at W
    simp at H
    omega
  have L (p : ℕ) (hp : p∈t.primeFactors) : r ≤ p := by
    have P := (Nat.prime_of_mem_primeFactors hp).two_le
    have T : p∣n := (Nat.dvd_of_mem_primeFactors hp).trans (A.symm ▸ dvd_mul_left t r)
    exact Nat.minFac_le_of_dvd P T
  have B : r^2 ≤ t := by
    calc
      _ ≤ r^t.primeFactors.card := Nat.pow_le_pow_right hr.pos htF
      _ = ∏ x ∈ t.primeFactors, r := by simp
      _ ≤ ∏ x ∈ t.primeFactors, x := by exact Finset.prod_le_prod' L
      _ = t := Nat.prod_primeFactors_of_squarefree ST
  have Z : (r:ℤ)^2 ≤ t := by exact_mod_cast B
  have G := product_defect_prime_complement r t hr C
  have W := mul_le_mul_of_nonneg_right Z (show 0 ≤ (t:ℤ) by positivity)
  change (r:ℤ)*n ≤ _
  rw [A]
  push_cast
  nlinarith only [G,W]


-- GlobalDeficitTwiceOddUpperPowerClosed
theorem upper_prime_power_at_most_five_fourths (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    4*upperDefect (p^(k+1)) ≤ 5*(p:ℤ)^k := by
  let n := p^(k+1)
  let X : ℤ := (p:ℤ)^k
  let S : ℤ := upperDefect n
  have P : 0 < X := by dsimp [X]; exact pow_pos (by exact_mod_cast hp.pos) _
  have N : (n:ℤ)=(p:ℤ)*X := by simp [n,X,pow_succ,mul_comm]
  have T : (n.totient:ℤ)=(n:ℤ)-X := by
    have H := lower_prime_power_weight p k hp
    change lowerDefect n=X at H
    unfold lowerDefect at H
    omega
  have U : (sg n:ℤ)=(n:ℤ)+S := by unfold S upperDefect; ring
  have Q : productDefect n=X := product_defect_prime_power p k hp
  unfold productDefect at Q
  rw [T,U,N] at Q
  have E : X*((p:ℤ)*X-((p:ℤ)-1)*S)=X*1 := by nlinarith only [Q]
  have F := mul_left_cancel₀ (ne_of_gt P) E
  have D : (5:ℤ) ≤ p := by exact_mod_cast h5
  have Y := mul_nonneg (show 0 ≤ (p:ℤ)-5 by omega) (show 0 ≤ S-X by
    have H := upper_prime_power_weight p k hp
    change X ≤ S at H
    omega)
  change 4*S ≤ 5*X
  nlinarith only [F,Y]

theorem twice_odd_upper_core_not_prime_power (a p e : ℕ) (hp : p.Prime) (he : 0 < e)
    (ha : a%2=1) (hb : p^e%2=1) (hN : 2*p^e=2*a+12)
    (hPhi : (2*p^e).totient=(2*a).totient+12) (hSig : sg (2*p^e)=sg (2*a)+12) : False := by
  obtain ⟨P,_,E⟩ := twice_odd_prime_power_core_shape a (p^e) p e ha hb hp he hN hPhi hSig
    (Or.inr rfl)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  let b := p^(k+1)
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have P5 : 5 ≤ p := by have := hp.two_le; omega
  have SFree := twice_odd_power_partner_squarefree a p k hp P5 (by omega) ha (by omega)
    (Or.inr ⟨N,T⟩)
  have A1 : 1 < a := by
    have z := Nat.pow_le_pow_right hp.pos (show 2 ≤ k+1 by omega)
    change p^2 ≤ b at z
    have w := Nat.pow_le_pow_left P5 2
    omega
  have Card : 3 ≤ a.primeFactors.card := by
    by_contra! L
    have L1 := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr A1)
    have A := Nat.prod_primeFactors_of_squarefree SFree
    by_cases C : a.primeFactors.card=1
    · obtain ⟨r,R⟩ := Finset.card_eq_one.mp C
      have hpR := Nat.prime_of_mem_primeFactors (show r∈a.primeFactors by simp [R])
      rw [R,Finset.prod_singleton] at A
      exact twice_odd_lower_core_not_prime_power b r 0 hpR (by simpa [A] using ha)
        hb (by simpa [A] using hN) (by simpa [A] using hPhi) (by simpa [A] using hSig)
    · obtain ⟨r,s,RN,R⟩ := Finset.card_eq_two.mp (show a.primeFactors.card=2 by omega)
      have hr := Nat.prime_of_mem_primeFactors (show r∈a.primeFactors by simp [R])
      have hs := Nat.prime_of_mem_primeFactors (show s∈a.primeFactors by simp [R])
      rw [R,Finset.prod_insert (by simpa using RN),Finset.prod_singleton] at A
      exact twice_odd_smaller_core_not_two_primes a b r s ha hb hN hPhi hSig hr hs A.symm
  have LB := squarefree_product_defect_at_least_min_prime_times a SFree Card
  have R : a.minFac∈a.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd a,by omega⟩
  have MR := twice_odd_power_partner_prime_bound a p k _ hp P5 (by omega) R ha (by omega)
    (Or.inr ⟨N,T⟩)
  have MZ : (7:ℤ) ≤ a.minFac := by exact_mod_cast (show 7 ≤ a.minFac by omega)
  have M7 := mul_le_mul_of_nonneg_right MZ (show 0 ≤ (a:ℤ) by positivity)
  have NZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast N
  have TZ : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast T
  have SZ : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast S
  have H : productDefect a=productDefect b+12*upperDefect b+4*(b.totient:ℤ)-12 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have F : productDefect b=(p:ℤ)^k := product_defect_prime_power p k hp
  have V : lowerDefect b=(p:ℤ)^k := lower_prime_power_weight p k hp
  have W : 4*upperDefect b ≤ 5*(p:ℤ)^k := upper_prime_power_at_most_five_fourths p k hp P5
  unfold lowerDefect at V
  have PP : (5:ℤ) ≤ p := by exact_mod_cast P5
  have PB : (b:ℤ)=(p:ℤ)*(p:ℤ)^k := by simp [b,pow_succ,mul_comm]
  have Pk : (25:ℤ) ≤ (p:ℤ)^k := by
    have A := Nat.pow_le_pow_left P5 2
    have B := Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)
    exact_mod_cast (A.trans B)
  have X := mul_nonneg (show 0 ≤ (p:ℤ)-5 by omega) (show 0 ≤ (p:ℤ)^k by positivity)
  nlinarith only [LB,M7,NZ,H,F,V,W,PB,Pk,X]


-- GlobalDeficitTwiceOddThreeExact
theorem twice_odd_exact_three_cores_force_upper_square (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) :
    v=u+2 ∧ v.totient=u.totient+6 ∧ sg v=sg u+1 ∧ u%24=23 ∧
      (∃ t : ℕ, v=t^2) ∧
      (∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ 0 < e ∧ (u=p^e ∨ v=p^e)) := by
  have C (n : ℕ) (H : n%3 ≠ 0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=>H (Nat.mod_eq_zero_of_dvd D)
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts (3*u) (3*v) (by omega) (by omega) hN hPhi hSig
  rw [Nat.totient_mul (C v cV),Nat.totient_mul (C u cU),show Nat.totient 3=2 by decide] at T
  unfold sg at S
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (C v cV),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (C u cU),
      show (ArithmeticFunction.sigma 1) 3=4 by decide] at S
  change 4*sg v=4*sg u+4 at S
  have V : v=u+2 := by omega
  have F : v.totient=u.totient+6 := by omega
  have G : sg v=sg u+1 := by omega
  have U3 : u%3=2 := by omega
  have Ueven : sg u%2=0 := by
    by_contra H
    obtain ⟨t,W⟩ := odd_core_odd_sigma_is_square u hu (by omega)
    rw [W,Nat.pow_mod] at U3
    have B := Nat.mod_lt t (by decide : 0 < 3)
    generalize t%3=x at U3 B
    interval_cases x <;> contradiction
  obtain ⟨q,Q⟩ := odd_core_odd_sigma_is_square v hv (by omega)
  have V8 : v%8=1 := by
    have E : q%2=1 := by
      by_contra H
      have qEven : q%2=0 := by omega
      rw [Q,Nat.pow_mod,qEven] at hv
      contradiction
    rw [Q,Nat.pow_mod]
    have B := Nat.mod_lt q (by decide : 0 < 8)
    have E' : (q%8)%2=1 := by omega
    generalize q%8=x at E' B ⊢
    interval_cases x <;> first | decide | contradiction
  have R : u%24=23 := by omega
  have A : Even u.totient := Nat.totient_even (by omega)
  have W : u.totient%4=2 ∨ v.totient%4=2 := by
    obtain ⟨w,W⟩ := A
    omega
  refine ⟨V,F,G,R,⟨q,Q⟩,?_⟩
  rcases W with H|H
  · obtain ⟨p,e,P,D,J,E⟩ := odd_totient_two_exact_prime_power u hu H
    exact ⟨p,e,P,D,J,Or.inl E⟩
  · obtain ⟨p,e,P,D,J,E⟩ := odd_totient_two_exact_prime_power v hv H
    exact ⟨p,e,P,D,J,Or.inr E⟩

theorem gap_two_upper_sigma_one_lower_not_prime_power (p e v : ℕ) (hp : p.Prime)
    (he : 0 < e) (N : v=p^e+2) (T : v.totient=(p^e).totient+6)
    (S : sg v=sg (p^e)+1) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  let u := p^(k+1)
  have NZ : (v:ℤ)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : (v.totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have SZ : (sg v:ℤ)=(sg u:ℤ)+1 := by exact_mod_cast S
  have H : productDefect v=productDefect u-2*(u:ℤ)-6*upperDefect u-(u.totient:ℤ)-2 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have P : productDefect u=(p:ℤ)^k := product_defect_prime_power p k hp
  have U : (p:ℤ)^k ≤ upperDefect u := upper_prime_power_weight p k hp
  have NV := product_defect_nonneg v
  have P0 : 0 ≤ (p:ℤ)^k := by positivity
  have U0 : 0 ≤ (u:ℤ) := by positivity
  have T0 : 0 ≤ (u.totient:ℤ) := by positivity
  linarith only [H,P,U,NV,P0,U0,T0]

theorem twice_odd_exact_three_cores_force_upper_prime_square_power (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) :
    u%24=23 ∧ ∃ p k : ℕ, p.Prime ∧ p%4=3 ∧ 0 < k ∧ v=p^(2*k) := by
  obtain ⟨N,T,S,R,⟨q,Q⟩,p,e,hp,P,E,H⟩ :=
    twice_odd_exact_three_cores_force_upper_square u v hu hv cU cV hN hPhi hSig
  refine ⟨R,?_⟩
  rcases H with L|U
  · exact (gap_two_upper_sigma_one_lower_not_prime_power p e v hp E (by simpa [L] using N)
      (by simpa [L] using T) (by simpa [L] using S)).elim
  · have F : v.factorization p=e := by simp [U,hp.factorization_pow]
    have K : v.factorization p=2*q.factorization p := by
      have q0 : q ≠ 0 := by
        intro A
        subst q
        simp at Q
        omega
      rw [Q,Nat.factorization_pow]
      simp
    have X : e=2*q.factorization p := by omega
    exact ⟨p,q.factorization p,hp,P,by omega,U.trans (by rw [←X])⟩


-- GlobalDeficitTwiceOddThreeRepeat
theorem gap_two_upper_power_prime_bound (u p k r : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hu : u%2=1) (po : p%2=1) (hr : r∈u.primeFactors)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6) : p+2 ≤ r := by
  have D := Nat.dvd_of_mem_primeFactors hr
  have Rodd : r%2=1 := by
    by_contra H
    have V : r%2=0 := by omega
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
    omega
  have NE : r ≠ p := by
    rintro rfl
    have W : r∣u+2 := N ▸ dvd_pow_self r (by omega)
    have E := Nat.dvd_sub W D
    have W2 : r∣2 := by simpa using E
    have := Nat.le_of_dvd (by decide : 0 < 2) W2
    omega
  by_contra! R
  have R2 : (r:ℤ)+2 ≤ p := by exact_mod_cast (show r+2 ≤ p by omega)
  have PP : (5:ℤ) ≤ p := by exact_mod_cast p5
  have A := lower_prime_power_weight p k hp
  have NZ : (p:ℤ)^(k+1)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : ((p^(k+1)).totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have L : lowerDefect u=(p:ℤ)^k+4 := by
    unfold lowerDefect at *
    push_cast at A
    omega
  have G := divisor_prime_times_lower_defect u r hr
  have M := mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ (p:ℤ)-2 by omega) (lower_nonneg u)
  rw [L] at G M
  rw [pow_succ] at NZ
  have J : (p:ℤ)^2 ≤ (p:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  nlinarith only [G,M,NZ,J,PP,sq_nonneg ((p:ℤ)-2)]

theorem gap_two_upper_power_common_divisor (u p k d : ℕ) (hp : p.Prime)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6)
    (D : d∣u) (E : d∣u.totient) : d∣2*(2*p+1) := by
  have P := hp.two_le
  have Z : p * (p^(k+1)).totient = (p-1)*p^(k+1) := by
    rw [Nat.totient_prime_pow_succ hp,pow_succ]
    ring
  rw [T,N,Nat.mul_add p,Nat.mul_add (p-1)] at Z
  have K : (p-1)*u=p*u.totient+2*(2*p+1) := by omega
  have A := dvd_mul_of_dvd_right D (p-1)
  have B := dvd_mul_of_dvd_right E p
  rw [K] at A
  simpa using Nat.dvd_sub A B

theorem gap_two_upper_power_repeated_prime_unique (u p k r : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hu : u%2=1) (po : p%2=1) (hr : r.Prime)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6)
    (D : r^2∣u) : r=2*p+1 ∧ ¬r^3∣u := by
  have R : r∣u := (dvd_pow_self r (by decide : (2:ℕ) ≠ 0)).trans D
  have RF := Nat.mem_primeFactors.mpr ⟨hr,R,by omega⟩
  have L := gap_two_upper_power_prime_bound u p k r hp p5 hk hu po RF N T
  have W := Nat.totient_dvd_of_dvd D
  rw [Nat.totient_prime_pow_succ hr,pow_one] at W
  have Q : r∣u.totient := (dvd_mul_right r _).trans W
  have Y := gap_two_upper_power_common_divisor u p k r hp N T R Q
  have Y2 : r ∣ 2*p+1 := by
    rcases hr.dvd_mul.mp Y with A|A
    · have := Nat.le_of_dvd (by decide : 0 < 2) A
      omega
    · exact A
  have RR : r=2*p+1 := by
    obtain ⟨x,H⟩ := Y2
    have X : x=1 := by
      by_contra C
      have X0 : x ≠ 0 := by rintro rfl; simp at H
      have XX := Nat.mul_le_mul_left r (show 2 ≤ x by omega)
      omega
    simp [X] at H
    omega
  refine ⟨RR,?_⟩
  intro F
  have W3 := Nat.totient_dvd_of_dvd F
  rw [Nat.totient_prime_pow_succ hr] at W3
  have Q2 : r^2∣u.totient := (dvd_mul_right (r^2) _).trans W3
  have V := gap_two_upper_power_common_divisor u p k (r^2) hp N T D Q2
  rw [←RR] at V
  have V2 := Nat.le_of_dvd (by have := hr.pos; omega : 0 < 2*r) V
  have RP := Nat.mul_le_mul_left r (show 3 ≤ r by omega)
  nlinarith only [V2,RP,hr.pos]


-- GlobalDeficitProductThreePrimes
theorem product_defect_prime_power_complement (r k t : ℕ) (hr : r.Prime)
    (hc : (r^(k+1)).Coprime t) :
    (r:ℤ)^k*(t:ℤ)^2 ≤ productDefect (r^(k+1)*t) := by
  let s := r^(k+1)
  have D : productDefect s=(r:ℤ)^k := product_defect_prime_power r k hr
  have B := product_defect_nonneg t
  change _ ≤ productDefect (s*t)
  unfold productDefect sg at B D ⊢
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc]
  push_cast
  let M : ℤ := (↑(ArithmeticFunction.sigma 1 s):ℤ)*s.totient
  have F := mul_nonneg (show 0 ≤ M by unfold M; positivity) B
  have K : M=(s:ℤ)^2-(r:ℤ)^k := by unfold M; linarith only [D]
  rw [show (↑(ArithmeticFunction.sigma 1 s):ℤ)*(↑(ArithmeticFunction.sigma 1 t))*
      ((s.totient:ℤ)*t.totient) =
      M*((↑(ArithmeticFunction.sigma 1 t):ℤ)*t.totient) by unfold M; ring]
  nlinarith only [F,congrArg (fun x : ℤ => x*(t:ℤ)^2) K]

theorem product_defect_at_least_min_prime_times_of_three
    (n : ℕ) (H : 3 ≤ n.primeFactors.card) : (n.minFac:ℤ)*n ≤ productDefect n := by
  have H1 : n ≠ 1 := by rintro rfl; simp at H
  have H0 : n ≠ 0 := by rintro rfl; simp at H
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime H1
  have R : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,Nat.minFac_dvd n,H0⟩
  obtain ⟨k,t,A,C,S⟩ := extract_specified_prime_power n r R
  have T0 : 0 < t := by
    by_contra! L
    have X : t=0 := by omega
    rw [X,mul_zero] at A
    contradiction
  have htF : 2 ≤ t.primeFactors.card := by
    rw [S] at H
    have W := Finset.card_union_le ({r}:Finset ℕ) t.primeFactors
    simp at W H
    omega
  have L (p : ℕ) (hp : p∈t.primeFactors) : r ≤ p := by
    have P := (Nat.prime_of_mem_primeFactors hp).two_le
    have T : p∣n := (Nat.dvd_of_mem_primeFactors hp).trans (A.symm ▸ dvd_mul_left t _)
    exact Nat.minFac_le_of_dvd P T
  have B : r^2 ≤ t := by
    calc
      _ ≤ r^t.primeFactors.card := Nat.pow_le_pow_right hr.pos htF
      _ = ∏ x ∈ t.primeFactors, r := by simp
      _ ≤ ∏ x ∈ t.primeFactors, x := by exact Finset.prod_le_prod' L
      _ ≤ t := Nat.le_of_dvd T0 (Nat.prod_primeFactors_dvd t)
  have Z : (r:ℤ)^2 ≤ t := by exact_mod_cast B
  have G := product_defect_prime_power_complement r k t hr C
  have W := mul_le_mul_of_nonneg_right Z (show 0 ≤ (r:ℤ)^k*(t:ℤ) by positivity)
  change (r:ℤ)*n ≤ _
  rw [A]
  push_cast
  rw [pow_succ]
  nlinarith only [G,W]

theorem gap_two_upper_power_at_most_two_distinct (u p k : ℕ) (hp : p.Prime) (p5 : 5 ≤ p)
    (hk : 2 ≤ k) (hu : u%2=1) (po : p%2=1)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6)
    (S : sg (p^(k+1))=sg u+1) : u.primeFactors.card ≤ 2 := by
  by_contra! L
  let v := p^(k+1)
  have H : 3 ≤ u.primeFactors.card := by omega
  have Low := product_defect_at_least_min_prime_times_of_three u H
  have u1 : 1 < u := by
    have P := Nat.pow_le_pow_left p5 2
    have Q := Nat.pow_le_pow_right hp.pos (show 2 ≤ k+1 by omega)
    omega
  have R : u.minFac∈u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd u,by omega⟩
  have Q := gap_two_upper_power_prime_bound u p k u.minFac hp p5 hk hu po R N T
  have W := mul_le_mul_of_nonneg_right (show (7:ℤ) ≤ u.minFac by exact_mod_cast (show 7 ≤ u.minFac by omega))
    (show 0 ≤ (u:ℤ) by positivity)
  have NZ : (v:ℤ)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : (v.totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have SZ : (sg v:ℤ)=(sg u:ℤ)+1 := by exact_mod_cast S
  have EQ : productDefect u=productDefect v+2*(v:ℤ)+6*upperDefect v+(v.totient:ℤ)-2 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have PV : productDefect v=(p:ℤ)^k := product_defect_prime_power p k hp
  have PL : lowerDefect v=(p:ℤ)^k := lower_prime_power_weight p k hp
  have PU : 4*upperDefect v ≤ 5*(p:ℤ)^k := upper_prime_power_at_most_five_fourths p k hp p5
  unfold lowerDefect at PL
  have P5Z : (5:ℤ) ≤ p := by exact_mod_cast p5
  have VV : (v:ℤ)=(p:ℤ)*(p:ℤ)^k := by simp [v,pow_succ,mul_comm]
  have V25 : (25:ℤ) ≤ (p:ℤ)^k := by
    exact_mod_cast ((Nat.pow_le_pow_left p5 2).trans (Nat.pow_le_pow_right hp.pos hk))
  have J := mul_nonneg (show 0 ≤ (p:ℤ)-5 by omega) (show 0 ≤ (p:ℤ)^k by positivity)
  nlinarith only [Low,W,NZ,EQ,PV,PL,PU,VV,V25,J]


-- GlobalDeficitTwiceOddThreeClosed
private theorem gap_two_repeated_pair_defect_lt (p r s k : ℕ) (p7 : 7 ≤ p)
    (R : r=2*p+1) (N : p^(k+1)=r^2*s+2) (hk : 3 ≤ k) :
    (s:ℤ)+2*r+1 < (p:ℤ)^(k-1) := by
  let X : ℤ := (p:ℤ)^(k-1)
  have PP : (7:ℤ) ≤ p := by exact_mod_cast p7
  have P2 : (p:ℤ)^2 ≤ X := pow_le_pow_right₀ (by omega) (by omega)
  have RZ : (r:ℤ)=2*(p:ℤ)+1 := by exact_mod_cast R
  have NZ : (p:ℤ)^2*X=(r:ℤ)^2*s+2 := by
    have H : (p:ℤ)^(k+1)=(r:ℤ)^2*s+2 := by exact_mod_cast N
    have E : k+1=2+(k-1) := by omega
    nth_rw 1 [E,pow_add] at H
    exact H
  have RS : 4*(p:ℤ)^2 ≤ (r:ℤ)^2 := by
    rw [RZ]
    nlinarith only [PP]
  have B := mul_le_mul_of_nonneg_right RS (show 0 ≤ (s:ℤ) by positivity)
  have Q : 4*(s:ℤ) ≤ X := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)^2 by positivity)
    nlinarith only [NZ,B]
  have I : 16*(p:ℤ)+12 < 3*(p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
  change (s:ℤ)+2*r+1 < X
  linarith only [Q,P2,I,RZ]

theorem gap_two_upper_even_power_impossible (u p j : ℕ) (hp : p.Prime) (p7 : 7 ≤ p)
    (po : p%2=1) (hj : 0 < j) (hu : u%2=1)
    (N : p^(2*j)=u+2) (T : (p^(2*j)).totient=u.totient+6)
    (S : sg (p^(2*j))=sg u+1) : False := by
  obtain ⟨k,E⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*j ≠ 0 by omega)
  rw [E] at N T S
  change p^(k+1)=u+2 at N
  change (p^(k+1)).totient=u.totient+6 at T
  change sg (p^(k+1))=sg u+1 at S
  have DZ : defect (p^(k+1))=defect u+3 := by unfold defect; omega
  have D0 := (small_defect_classification u).1
  have K : 3 ≤ k := by
    by_contra! L
    have H : k=1 := by omega
    subst k
    rw [defect_prime_pow p 1 hp] at DZ
    norm_num [Finset.sum_range_succ] at DZ
    omega
  have P : 0 ≤ (p:ℤ) := by positivity
  have PP : (7:ℤ) ≤ p := by exact_mod_cast p7
  have A : (p:ℤ)^(k-1)+p ≤ defect (p^(k+1)) := by
    rw [defect_prime_pow p k hp]
    have Kp : k-1+1=k := by omega
    conv_rhs => rw [←Kp,Finset.sum_range_succ]
    have R : 1∈Finset.range (k-1) := Finset.mem_range.mpr (by omega)
    have G := Finset.single_le_sum (f:=fun i => (p:ℤ)^i) (fun i _ => pow_nonneg P i) R
    rw [pow_one] at G
    omega
  have X : (p:ℤ)^2 ≤ (p:ℤ)^(k-1) := pow_le_pow_right₀ (by omega) (by omega)
  have P2 : (49:ℤ) ≤ (p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
  have C := gap_two_upper_power_at_most_two_distinct u p k hp (by omega) (by omega) hu po N T S
  have U1 : 1 < u := by
    have G := Nat.pow_le_pow_right hp.pos (show 2 ≤ k+1 by omega)
    have B := Nat.pow_le_pow_left p7 2
    omega
  have C1 := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr U1)
  have PF := Nat.prod_primeFactors_pow_factorization (show u ≠ 0 by omega)
  by_cases C2 : u.primeFactors.card=1
  · obtain ⟨r,H⟩ := Finset.card_eq_one.mp C2
    have R : r∈u.primeFactors := by simp [H]
    have Pr := Nat.prime_of_mem_primeFactors R
    have D := Pr.factorization_pos_of_dvd (by omega : u ≠ 0) (Nat.dvd_of_mem_primeFactors R)
    rw [H,Finset.prod_singleton] at PF
    rw [PF] at N T S
    exact gap_two_upper_sigma_one_lower_not_prime_power r _ (p^(k+1)) Pr D N T S
  · obtain ⟨r,s,RS,F⟩ := Finset.card_eq_two.mp (show u.primeFactors.card=2 by omega)
    have R : r∈u.primeFactors := by simp [F]
    have J : s∈u.primeFactors := by simp [F]
    have Pr := Nat.prime_of_mem_primeFactors R
    have Ps := Nat.prime_of_mem_primeFactors J
    have Rpos := Pr.factorization_pos_of_dvd (by omega : u ≠ 0) (Nat.dvd_of_mem_primeFactors R)
    have Spos := Ps.factorization_pos_of_dvd (by omega : u ≠ 0) (Nat.dvd_of_mem_primeFactors J)
    let i := u.factorization r
    let l := u.factorization s
    rw [F,Finset.prod_insert (by simpa using RS),Finset.prod_singleton] at PF
    change u=r^i*s^l at PF
    have i2 : i ≤ 2 := by
      by_contra! H
      have D : r^3∣u := by rw [PF]; exact (pow_dvd_pow r H).trans (dvd_mul_right _ _)
      have V := gap_two_upper_power_repeated_prime_unique u p k r hp (by omega) (by omega)
        hu po Pr N T ((pow_dvd_pow r (by decide : (2:ℕ) ≤ 3)).trans D)
      exact V.2 D
    have l2 : l ≤ 2 := by
      by_contra! H
      have D : s^3∣u := by rw [PF]; exact (pow_dvd_pow s H).trans (dvd_mul_left _ _)
      have V := gap_two_upper_power_repeated_prime_unique u p k s hp (by omega) (by omega)
        hu po Ps N T ((pow_dvd_pow s (by decide : (2:ℕ) ≤ 3)).trans D)
      exact V.2 D
    have iPos : 0 < i := Rpos
    have lPos : 0 < l := Spos
    have OrI : i=1 ∨ i=2 := by omega
    have OrL : l=1 ∨ l=2 := by omega
    have rep (q : ℕ) (Pq : q.Prime) (D : q^2∣u) : q=2*p+1 :=
      (gap_two_upper_power_repeated_prime_unique u p k q hp (by omega) (by omega) hu po Pq N T D).1
    have exclude (q w : ℕ) (Hq : q.Prime) (Hw : w.Prime) (Hne : q ≠ w) (U : u=q^2*w) : False := by
      have R := rep q Hq (U ▸ dvd_mul_right _ _)
      have A2 := gap_two_repeated_pair_defect_lt p q w k p7 R (by simpa [U] using N) K
      rw [U,defect_prime_square_times_prime q w Hq Hw Hne] at DZ
      linarith only [PP,A,DZ,A2]
    rcases OrI with I|I <;> rcases OrL with L|L
    · have U : u=r*s := by simpa [I,L] using PF
      have B := defect_coprime r s ((Nat.coprime_primes Pr Ps).mpr RS)
      have d1 := defect_prime_pow r 0 Pr
      have d2 := defect_prime_pow s 0 Ps
      have t1 := lower_prime_power_weight r 0 Pr
      have t2 := lower_prime_power_weight s 0 Ps
      norm_num at d1 d2 t1 t2
      have h1 : upperDefect r=1 := by unfold defect lowerDefect upperDefect at *; linarith only [d1,t1]
      have h2 : upperDefect s=1 := by unfold defect lowerDefect upperDefect at *; linarith only [d2,t2]
      rw [d1,d2,t1,t2,h1,h2] at B
      rw [U] at DZ
      linarith only [PP,P2,X,A,DZ,B]
    · exact exclude s r Ps Pr RS.symm (by simpa [I,L,mul_comm] using PF)
    · exact exclude r s Pr Ps RS (by simpa [I,L] using PF)
    · rw [I,L] at PF
      have RR := rep r Pr (PF ▸ dvd_mul_right _ _)
      have SS := rep s Ps (PF ▸ dvd_mul_left _ _)
      omega

theorem twice_odd_exact_three_cores_impossible (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) : False := by
  obtain ⟨_,p,k,hp,P,K,V⟩ := twice_odd_exact_three_cores_force_upper_prime_square_power
    u v hu hv cU cV hN hPhi hSig
  obtain ⟨N,T,S,_,_,_⟩ := twice_odd_exact_three_cores_force_upper_square u v hu hv cU cV hN hPhi hSig
  have NP : p ≠ 3 := by
    rintro rfl
    exact cV (Nat.mod_eq_zero_of_dvd (V ▸ dvd_pow_self 3 (by omega)))
  exact gap_two_upper_even_power_impossible u p k hp (by have := hp.two_le; omega)
    (by omega) K hu (by simpa [V] using N) (by simpa [V] using T) (by simpa [V] using S)


-- GlobalDeficitTwiceOddThreeDeep
private theorem odd_multiplier_even_mod_four (a b : ℕ) (H : a%2=1) (E : Even b) :
    (a*b)%4=b%4 := by
  obtain ⟨x,X⟩ := E
  have B : b%4=0 ∨ b%4=2 := by omega
  have A : a%4=1 ∨ a%4=3 := by omega
  rw [Nat.mul_mod]
  rcases A with A|A <;> rcases B with B|B <;> rw [A,B]

private theorem prime_power_one_mod_three_of_phi (v p e : ℕ)
    (hp : p.Prime) (he : 0 < e) (H : v=p^e) (V : v%3 ≠ 0) (T : v.totient%3=0) :
    v%3=1 := by
  have P : p%3 ≠ 0 := by
    intro P0
    rw [H,Nat.pow_mod,P0,zero_pow (by omega : e ≠ 0)] at V
    exact V rfl
  have F : p^(e-1)%3 ≠ 0 := by
    intro H0
    have D := Nat.dvd_of_mod_eq_zero H0
    exact P (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow D))
  have D : (p-1)%3=0 := by
    rw [H,Nat.totient_prime_pow hp he,Nat.mul_mod] at T
    have J : p^(e-1)%3=1 ∨ p^(e-1)%3=2 := by omega
    by_contra K
    have L : (p-1)%3=1 ∨ (p-1)%3=2 := by omega
    rcases J with J|J <;> rcases L with L|L <;> rw [J,L] at T <;> contradiction
  have P1 : p%3=1 := by have := hp.two_le; omega
  rw [H,Nat.pow_mod,P1,one_pow]
  decide

theorem twice_odd_deep_lower_three_forces_power (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (u2 : 2 < u) (v2 : 2 < v) (hk : 0 < k)
    (hN : 2*(3*v)=2*(3^(k+1)*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3^(k+1)*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3^(k+1)*u))+12) :
    v=3^k*u+2 ∧ v.totient=3^k*u.totient+6 ∧
      4*sg v=sg (3^(k+1))*sg u+4 ∧
      (∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ p ≠ 3 ∧ 0 < e ∧ u=p^e) := by
  have C (n : ℕ) (H : n%3 ≠ 0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=>H (Nat.mod_eq_zero_of_dvd D)
  have CX := (C u cU).pow_left (k+1)
  have Vodd : (3*v)%2=1 := by omega
  have Uodd : (3^(k+1)*u)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod (3:ℕ),show 3%2=1 by decide,one_pow,hu]
    decide
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts _ _ Uodd Vodd hN hPhi hSig
  have N0 : v=3^k*u+2 := by rw [pow_succ'] at N; nlinarith only [N]
  rw [Nat.totient_mul (C v cV),Nat.totient_mul CX,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
    show Nat.totient 3=2 by decide] at T
  have T0 : v.totient=3^k*u.totient+6 := by nlinarith only [T]
  unfold sg at S
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (C v cV),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime CX,
      show (ArithmeticFunction.sigma 1) 3=4 by decide] at S
  have EvenU := Nat.totient_even u2
  have EvenV := Nat.totient_even v2
  have O : 3^k%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
  have M := odd_multiplier_even_mod_four (3^k) u.totient O EvenU
  have W : u.totient%4=2 ∨ v.totient%4=2 := by
    obtain ⟨w,W⟩ := EvenU
    omega
  have P3 : 3∣3^k := dvd_pow_self 3 (by omega)
  have N3 : v%3=2 := by
    have X := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left P3 u)
    omega
  have T3 : v.totient%3=0 := by
    have X := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left P3 u.totient)
    omega
  refine ⟨N0,T0,S,?_⟩
  rcases W with L|R
  · obtain ⟨p,e,P,Q,H,J⟩ := odd_totient_two_exact_prime_power u hu L
    have Pn : p ≠ 3 := by
      rintro rfl
      exact cU (Nat.mod_eq_zero_of_dvd (J ▸ dvd_pow_self 3 (by omega)))
    exact ⟨p,e,P,Q,Pn,H,J⟩
  · obtain ⟨p,e,P,_,H,J⟩ := odd_totient_two_exact_prime_power v hv R
    have Y := prime_power_one_mod_three_of_phi v p e P H J cV T3
    omega


-- GlobalDeficitTwiceOddThreeDeepLowerClosed
theorem sigma_three_power_lower (k : ℕ) (hk : 0 < k) :
    13*(3:ℕ)^k ≤ 3*sg (3^(k+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  unfold sg
  change 13*3^(j+1) ≤ 3*ArithmeticFunction.sigma 1 (3^(j+1+1))
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  rw [pow_succ (3:ℕ) (j+1),pow_succ (3:ℕ) j]
  omega

theorem gap_ternary_scaled_lower_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (p7 : 7 ≤ p) (he : 0 < e) (hk : 0 < k) (hu : 2 < u) (H : u=p^e)
    (N : v=3^k*u+2) (T : v.totient=3^k*u.totient+6)
    (S : 4*sg v=sg (3^(k+1))*sg u+4) : False := by
  obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [E] at H
  let B : ℤ := (3:ℤ)^k
  let X : ℤ := (p:ℤ)^j
  let A : ℤ := (sg (3^(k+1)):ℤ)
  let U : ℤ := (u:ℤ)
  let SU : ℤ := (sg u:ℤ)
  let TU : ℤ := (u.totient:ℤ)
  let TV : ℤ := (v.totient:ℤ)
  let SV : ℤ := (sg v:ℤ)
  have NZ : (v:ℤ)=B*U+2 := by dsimp [B,U]; exact_mod_cast N
  have TZ : TV=B*TU+6 := by dsimp [B,TV,TU]; exact_mod_cast T
  have SZ : 4*SV=A*SU+4 := by dsimp [A,SV,SU]; exact_mod_cast S
  have AS : 13*B ≤ 3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have SU0 : 0 ≤ SU := by dsimp [SU]; positivity
  have TU0 : 0 ≤ TU := by dsimp [TU]; positivity
  have TV0 : 0 ≤ TV := by dsimp [TV]; positivity
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have X1 : 1 ≤ X := by
    dsimp [X]
    exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have PP : (7:ℤ) ≤ p := by exact_mod_cast p7
  have PU : U=(p:ℤ)*X := by
    dsimp [U,X]
    rw [H]
    push_cast
    rw [Nat.succ_eq_add_one,pow_succ']
  have U2 : 13*X ≤ U^2 := by
    have H13 : 13 ≤ (p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
    rw [PU]
    have K := mul_le_mul_of_nonneg_right H13 (show 0 ≤ X by omega)
    have J := mul_le_mul_of_nonneg_left (show 1 ≤ X by omega) (show 0 ≤ (p:ℤ)^2*X by positivity)
    nlinarith only [K,J]
  have Q : productDefect u=X := by rw [H]; exact product_defect_prime_power p j hp
  have QZ : SU*TU=U^2-X := by unfold productDefect at Q; change U^2-SU*TU=X at Q; omega
  have F : 12*U^2 ≤ 13*SU*TU := by nlinarith only [U2,QZ]
  have V1 : 13*B*SU+12 ≤ 12*SV := by
    have M := mul_le_mul_of_nonneg_right AS SU0
    nlinarith only [SZ,M]
  have Prod := mul_le_mul_of_nonneg_right V1 TV0
  rw [TZ] at Prod
  have W := mul_le_mul_of_nonneg_right F (sq_nonneg B)
  have E1 : U ≤ SU := by
    have q := (upper_pos u (by omega)).le
    unfold upperDefect at q
    exact sub_nonneg.mp q
  have J := mul_le_mul_of_nonneg_left E1 B0
  have TN : 0 ≤ B*TU := mul_nonneg B0 TU0
  have UN : 0 ≤ B*U := mul_nonneg B0 (by dsimp [U]; positivity)
  have VQ := product_defect_nonneg v
  unfold productDefect at VQ
  change 0 ≤ (v:ℤ)^2-SV*TV at VQ
  rw [NZ,TZ] at VQ
  nlinarith only [Prod,W,J,TN,UN,VQ]

theorem twice_odd_deep_lower_three_impossible (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0) (hk : 0 < k)
    (hN : 2*(3*v)=2*(3^(k+1)*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3^(k+1)*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3^(k+1)*u))+12) : False := by
  have u2 : 2 < u := by
    by_contra! L
    have U : u=1 := by omega
    rw [U,mul_one] at hN hPhi hSig
    have O : 3^(k+1)%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
    exact twice_odd_lower_core_not_prime_power (3*v) 3 k (by decide) O (by omega) hN hPhi hSig
  have v2 : 2 < v := by
    have K : 0 < 3^(k+1) := by positivity
    have M := Nat.mul_pos K (show 0 < u by omega)
    omega
  obtain ⟨N,T,S,p,e,P,J,Q,E,U⟩ :=
    twice_odd_deep_lower_three_forces_power u v k hu hv cU cV u2 v2 hk hN hPhi hSig
  exact gap_ternary_scaled_lower_power_impossible u v p e k P (by have := P.two_le; omega) E hk u2 U N T S


-- GlobalDeficitTwiceOddThreeDeepUpper
private theorem odd_scale_phi_mod_four (a b : ℕ) (H : a%2=1) (E : Even b) :
    (a*b)%4=b%4 := by
  obtain ⟨x,X⟩ := E
  have B : b%4=0 ∨ b%4=2 := by omega
  have A : a%4=1 ∨ a%4=3 := by omega
  rw [Nat.mul_mod]
  rcases A with A|A <;> rcases B with B|B <;> rw [A,B]

private theorem phi_power_mod_three_forces_base (v p e : ℕ)
    (hp : p.Prime) (he : 0 < e) (H : v=p^e) (V : v%3 ≠ 0) (T : v.totient%3=0) :
    p%3=1 := by
  have P : p%3 ≠ 0 := by
    intro P0
    rw [H,Nat.pow_mod,P0,zero_pow (by omega : e ≠ 0)] at V
    exact V rfl
  have F : p^(e-1)%3 ≠ 0 := by
    intro H0
    have D := Nat.dvd_of_mod_eq_zero H0
    exact P (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow D))
  have D : (p-1)%3=0 := by
    rw [H,Nat.totient_prime_pow hp he,Nat.mul_mod] at T
    have J : p^(e-1)%3=1 ∨ p^(e-1)%3=2 := by omega
    by_contra K
    have L : (p-1)%3=1 ∨ (p-1)%3=2 := by omega
    rcases J with J|J <;> rcases L with L|L <;> rw [J,L] at T <;> contradiction
  have := hp.two_le
  omega

theorem twice_odd_deep_upper_three_power_split (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (hk : 0 < k)
    (hN : 2*(3^(k+1)*u)=2*(3*v)+12)
    (hPhi : (2*(3^(k+1)*u)).totient=(2*(3*v)).totient+12)
    (hSig : sg (2*(3^(k+1)*u))=sg (2*(3*v))+12) :
    3^k*u=v+2 ∧ 3^k*u.totient=v.totient+6 ∧
      sg (3^(k+1))*sg u=4*sg v+4 ∧
      ((∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ p ≠ 3 ∧ 0 < e ∧ u=p^e) ∨
       (∃ p e : ℕ, p.Prime ∧ p%12=7 ∧ 0 < e ∧ v=p^e)) := by
  have C (n : ℕ) (H : n%3 ≠ 0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=>H (Nat.mod_eq_zero_of_dvd D)
  have CX := (C u cU).pow_left (k+1)
  have Vodd : (3*v)%2=1 := by omega
  have O : 3^k%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
  have Uodd : (3^(k+1)*u)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod (3:ℕ),show 3%2=1 by decide,one_pow,hu]
    decide
  have u2 : 2 < u := by
    by_contra! L
    have U : u=1 := by omega
    rw [U,mul_one] at hN hPhi hSig
    have PO : 3^(k+1)%2=1 := by simpa [U] using Uodd
    exact twice_odd_upper_core_not_prime_power (3*v) 3 (k+1) (by decide) (by omega)
      Vodd PO hN hPhi hSig
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts _ _ Vodd Uodd hN hPhi hSig
  have N0 : 3^k*u=v+2 := by rw [pow_succ'] at N; nlinarith only [N]
  have v2 : 2 < v := by
    have A := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ k by omega)
    rw [pow_one] at A
    have D := Nat.mul_le_mul_right u A
    omega
  rw [Nat.totient_mul CX,Nat.totient_mul (C v cV),Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
    show Nat.totient 3=2 by decide] at T
  have T0 : 3^k*u.totient=v.totient+6 := by nlinarith only [T]
  unfold sg at S
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime CX,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (C v cV),
      show (ArithmeticFunction.sigma 1) 3=4 by decide] at S
  have EvenU := Nat.totient_even u2
  have M := odd_scale_phi_mod_four (3^k) u.totient O EvenU
  have W : u.totient%4=2 ∨ v.totient%4=2 := by
    obtain ⟨w,W⟩ := EvenU
    omega
  have P3 : 3∣3^k := dvd_pow_self 3 (by omega)
  have T3 : v.totient%3=0 := by
    have X := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left P3 u.totient)
    omega
  refine ⟨N0,T0,S,?_⟩
  rcases W with L|R
  · obtain ⟨p,e,P,Q,H,J⟩ := odd_totient_two_exact_prime_power u hu L
    have Pn : p ≠ 3 := by
      rintro rfl
      exact cU (Nat.mod_eq_zero_of_dvd (J ▸ dvd_pow_self 3 (by omega)))
    exact Or.inl ⟨p,e,P,Q,Pn,H,J⟩
  · obtain ⟨p,e,P,Q,H,J⟩ := odd_totient_two_exact_prime_power v hv R
    have Y := phi_power_mod_three_forces_base v p e P H J cV T3
    exact Or.inr ⟨p,e,P,by omega,H,J⟩


-- GlobalDeficitTwiceOddThreeDeepUpperShallowPowerClosed
theorem ternary_upper_deep_shallow_power_bound (u v p j k : ℕ)
    (hp : p.Prime) (p5 : 5 ≤ p) (hk : 0 < k) (H : v=p^(j+1))
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) :
    ((p:ℤ)-2)*(p:ℤ)^j ≤ 38 := by
  let B : ℤ := (3:ℤ)^k
  let X : ℤ := (p:ℤ)^j
  let A : ℤ := (sg (3^(k+1)):ℤ)
  have BV : (v:ℤ)=(p:ℤ)*X := by simp [H,X,pow_succ,mul_comm]
  have NZ : B*u=(v:ℤ)+2 := by dsimp [B]; exact_mod_cast N
  have TZ : B*u.totient=(v.totient:ℤ)+6 := by dsimp [B]; exact_mod_cast T
  have SZ : A*sg u=4*(sg v:ℤ)+4 := by dsimp [A]; exact_mod_cast S
  have AS : 13*B ≤ 3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have G := mul_le_mul_of_nonneg_right AS (show 0 ≤ (sg u:ℤ) by positivity)
  have UV : 4*upperDefect v ≤ 5*X := by
    rw [H]
    exact upper_prime_power_at_most_five_fourths p j hp p5
  have LV : lowerDefect v=X := by rw [H]; exact lower_prime_power_weight p j hp
  have D := (small_defect_classification u).1
  unfold upperDefect at UV
  unfold lowerDefect at LV
  unfold defect at D
  have M := mul_nonneg (show 0 ≤ B by dsimp [B]; positivity) D
  change _ ≤ 38
  nlinarith only [BV,NZ,TZ,SZ,G,UV,LV,M]

private theorem tiny_ternary_cases (u v k : ℕ)
    (hk : 0 < k) (vShape : v=7 ∨ v=19 ∨ v=31 ∨ v=49) (cu : u%3 ≠ 0)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  have K : k < 4 := by
    by_contra! L
    have Q := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) L
    have H := Nat.mul_le_mul_left (3^k) (show 1 ≤ u by omega)
    simp only [mul_one] at H
    rcases vShape with V|V|V|V <;> omega
  rcases vShape with rfl|rfl|rfl|rfl <;> interval_cases k <;> norm_num at N T S <;> try omega
  all_goals
    first
    | have U : u=1 := by omega
      subst u
      norm_num at T
      have J : Nat.totient 7=6 := by decide
      omega
    | have U : u=7 := by omega
      subst u
      have F : Nat.totient 7=6 := by decide
      have J : Nat.totient 19=18 := by decide
      omega
    | have U : u=11 := by omega
      subst u
      have F : Nat.totient 11=10 := by decide
      have J : Nat.totient 31=30 := by decide
      omega
    | have U : u=17 := by omega
      subst u
      have F : sg 9=13 := by decide
      have G : sg 17=18 := by decide
      have J : sg 49=57 := by decide
      rw [F,G,J] at S
      norm_num at S

theorem ternary_upper_deep_shallow_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (P : p%12=7) (he : 0 < e) (hk : 0 < k) (cu : u%3 ≠ 0) (H : v=p^e)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [E] at H
  have P7 : 7 ≤ p := by omega
  have B := ternary_upper_deep_shallow_power_bound u v p j k hp (by omega) hk H N T S
  have p7 : (7:ℤ) ≤ p := by exact_mod_cast P7
  have X1 : 1 ≤ (p:ℤ)^j := one_le_pow₀ (by omega)
  have X : (p:ℤ)-2 ≤ 38 := by
    have M := mul_nonneg (show 0 ≤ (p:ℤ)-2 by omega) (show 0 ≤ (p:ℤ)^j-1 by omega)
    nlinarith only [M,B]
  have J : j ≤ 1 := by
    by_contra! L
    have Q : (p:ℤ)^2 ≤ (p:ℤ)^j := pow_le_pow_right₀ (by omega) L
    have F : (49:ℤ) ≤ (p:ℤ)^2 := by nlinarith only [p7,sq_nonneg ((p:ℤ)-7)]
    have M := mul_le_mul_of_nonneg_right (show (5:ℤ) ≤ (p:ℤ)-2 by omega) (show 0 ≤ (p:ℤ)^j by positivity)
    nlinarith only [M,B,Q,F]
  have Z : v=7 ∨ v=19 ∨ v=31 ∨ v=49 := by
    have j01 : j=0 ∨ j=1 := by omega
    rcases j01 with rfl|rfl
    · simp only [Nat.succ_eq_add_one,zero_add,pow_one] at H
      omega
    · rw [pow_one] at B
      have G : p=7 := by
        by_contra H
        have K : (19:ℤ) ≤ p := by exact_mod_cast (show 19 ≤ p by omega)
        nlinarith only [B,K,sq_nonneg ((p:ℤ)-19)]
      subst p
      simp at H
      omega
  exact tiny_ternary_cases u v k hk Z cu N T S


-- GlobalDeficitTwiceOddThreeDeepUpperBothClosed
theorem ternary_upper_deep_power_small (u v p j k : ℕ)
    (hp : p.Prime) (p7 : 7 ≤ p) (hk : 0 < k) (H : u=p^(j+1))
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : 3^k*u < 75 := by
  let B : ℤ := (3:ℤ)^k
  let X : ℤ := (p:ℤ)^j
  let A : ℤ := (sg (3^(k+1)):ℤ)
  let U : ℤ := u
  let SU : ℤ := sg u
  let TU : ℤ := u.totient
  let TV : ℤ := v.totient
  let SV : ℤ := sg v
  let Z : ℤ := B*U
  have NZ : (v:ℤ)=Z-2 := by
    have h : B*U=(v:ℤ)+2 := by dsimp [B,U]; exact_mod_cast N
    dsimp [Z]
    omega
  have TZ : TV=B*TU-6 := by
    have h : B*TU=TV+6 := by dsimp [B,TU,TV]; exact_mod_cast T
    omega
  have SZ : A*SU=4*SV+4 := by dsimp [A,SV,SU]; exact_mod_cast S
  have AS : 13*B ≤ 3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have SU0 : 0 ≤ SU := by dsimp [SU]; positivity
  have TV0 : 0 ≤ TV := by dsimp [TV]; positivity
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have X1 : 1 ≤ X := by dsimp [X]; exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have PP : (7:ℤ) ≤ p := by exact_mod_cast p7
  have PU : U=(p:ℤ)*X := by
    dsimp [U,X]
    rw [H]
    push_cast
    rw [pow_succ']
  have U7 : 7*X ≤ U := by rw [PU]; exact mul_le_mul_of_nonneg_right PP (by omega)
  have U2 : 49*X ≤ U^2 := by
    have H49 : 49 ≤ (p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
    rw [PU]
    have K := mul_le_mul_of_nonneg_right H49 (show 0 ≤ X by omega)
    have J := mul_le_mul_of_nonneg_left X1 (show 0 ≤ (p:ℤ)^2*X by positivity)
    nlinarith only [K,J]
  have Q : productDefect u=X := by rw [H]; exact product_defect_prime_power p j hp
  have QZ : SU*TU=U^2-X := by unfold productDefect at Q; change U^2-SU*TU=X at Q; omega
  have L : lowerDefect u=X := by rw [H]; exact lower_prime_power_weight p j hp
  change U-TU=X at L
  have C : 4*upperDefect u ≤ 5*X := by
    rw [H]
    exact upper_prime_power_at_most_five_fourths p j hp (by omega)
  change 4*(SU-U) ≤ 5*X at C
  have V1 : 13*B*SU-12 ≤ 12*SV := by
    have M := mul_le_mul_of_nonneg_right AS SU0
    nlinarith only [SZ,M]
  have Prod := mul_le_mul_of_nonneg_right V1 TV0
  rw [TZ] at Prod
  have F := mul_le_mul_of_nonneg_right C B0
  have W := mul_le_mul_of_nonneg_right U2 (sq_nonneg B)
  have J := mul_le_mul_of_nonneg_right U7 B0
  have QQ := congrArg (fun x : ℤ => B^2*x) QZ
  have LL := congrArg (fun x : ℤ => B*x) L
  have VQ := product_defect_nonneg v
  unfold productDefect at VQ
  change 0 ≤ (v:ℤ)^2-SV*TV at VQ
  rw [NZ,TZ] at VQ
  have XB : 0 ≤ B*X := mul_nonneg B0 (by omega)
  by_contra! h
  have W75 : 75 ≤ Z := by dsimp [Z,B,U]; exact_mod_cast h
  have Pos : 0 < 36*Z^2-2660*Z+1176 := by
    have M := mul_nonneg (show 0 ≤ Z-75 by omega) (show 0 ≤ 36*Z-2660 by omega)
    nlinarith only [M,W75]
  dsimp only [Z] at VQ Pos
  nlinarith only [Prod, F, W, J, QQ, LL, VQ, XB, Pos]

theorem ternary_upper_deep_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (P : p%4=3) (pn : p ≠ 3) (he : 0 < e) (hk : 0 < k) (H : u=p^e)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  have p7 : 7 ≤ p := by have := hp.two_le; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have K := ternary_upper_deep_power_small u v p j k hp p7 hk H N T S
  have B : 3 ≤ (3:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ k by omega)
  have u7 : 7 ≤ u := by
    rw [H]
    exact p7.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega))
  have J : j=0 := by
    by_contra h
    have M := Nat.pow_le_pow_right hp.pos (show 2 ≤ j+1 by omega)
    rw [←H] at M
    nlinarith [Nat.mul_le_mul B u7, Nat.mul_le_mul B (show 49 ≤ u by nlinarith)]
  subst j
  simp at H
  subst u
  have k2 : k ≤ 2 := by
    by_contra! h
    have M := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 3 ≤ k by omega)
    exact (by omega : ¬27*p ≤ 3^k*p) (Nat.mul_le_mul_right p M)
  have p24 : p < 25 := by
    have M := Nat.mul_le_mul_right p B
    omega
  interval_cases k
  all_goals interval_cases p
  all_goals try norm_num at P N T S K hp
  all_goals try omega
  all_goals
    first
    | have V : v=19 := by omega
      subst v
      change 3*Nat.totient 7=Nat.totient 19+6 at T
      exact (by decide : ¬(3*Nat.totient 7=Nat.totient 19+6)) T
    | have V : v=31 := by omega
      subst v
      exact (by decide : ¬(sg 9*sg 11=4*sg 31+4)) S
    | have V : v=55 := by omega
      subst v
      exact (by decide : ¬(sg 9*sg 19=4*sg 55+4)) S
    | have V : v=67 := by omega
      subst v
      exact (by decide : ¬(3*Nat.totient 23=Nat.totient 67+6)) T
    | have V : v=61 := by omega
      subst v
      exact (by decide : ¬(9*Nat.totient 7=Nat.totient 61+6)) T

theorem twice_odd_deep_upper_three_impossible (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3 ≠ 0) (cV : v%3 ≠ 0)
    (hk : 0 < k)
    (hN : 2*(3^(k+1)*u)=2*(3*v)+12)
    (hPhi : (2*(3^(k+1)*u)).totient=(2*(3*v)).totient+12)
    (hSig : sg (2*(3^(k+1)*u))=sg (2*(3*v))+12) : False := by
  obtain ⟨N,T,S,⟨p,e,P,Q,R,E,H⟩|⟨p,e,P,Q,E,H⟩⟩ :=
    twice_odd_deep_upper_three_power_split u v k hu hv cU cV hk hN hPhi hSig
  · exact ternary_upper_deep_power_impossible u v p e k P Q R E hk H N T S
  · exact ternary_upper_deep_shallow_power_impossible u v p e k P Q E hk cU H N T S


-- GlobalDeficitTwiceOddThreeAllClosed
private theorem three_exact_unitary (n : ℕ) (hn : n ≠ 0) (D : 3∣n) :
    ∃ k t : ℕ, n=3^(k+1)*t ∧ t%3 ≠ 0 := by
  have P : Nat.Prime 3 := by decide
  obtain ⟨t,E,C⟩ := full_prime_power_unitary n 3 hn P
  have F := P.factorization_pos_of_dvd hn D
  obtain ⟨k,K⟩ := Nat.exists_eq_succ_of_ne_zero (show n.factorization 3 ≠ 0 by omega)
  rw [K] at C E
  refine ⟨k,t,E,?_⟩
  rw [Nat.coprime_pow_left_iff (by omega : 0 < k+1),Nat.Prime.coprime_iff_not_dvd P] at C
  exact fun H=>C (Nat.dvd_of_mod_eq_zero H)

theorem twice_odd_multiple_three_impossible (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1) (D : 3∣a)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12) : False := by
  have B : 3∣b := by omega
  obtain ⟨k,u,U,cU⟩ := three_exact_unitary a (by omega) D
  obtain ⟨l,v,V,cV⟩ := three_exact_unitary b (by omega) B
  have odd (x i w : ℕ) (E : x=3^(i+1)*w) (O : x%2=1) : w%2=1 := by
    rw [E,Nat.mul_mod,Nat.pow_mod (3:ℕ),show 3%2=1 by decide,one_pow] at O
    simpa using O
  have uo := odd a k u U ha
  have vo := odd b l v V hb
  have d9 (x i w : ℕ) (E : x=3^(i+1)*w) (P : 0 < i) : 9∣x := by
    rw [E]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2 ≤ i+1)) w
  have atLeastOne : k=0 ∨ l=0 := by
    by_contra! L
    have A9 := d9 a k u U (by omega)
    have B9 := d9 b l v V (by omega)
    omega
  rw [U,V] at N T S
  rcases atLeastOne with K|L
  · subst k
    simp only [zero_add,pow_one] at N T S
    by_cases J : l=0
    · subst l
      simp only [zero_add,pow_one] at N T S
      exact twice_odd_exact_three_cores_impossible u v uo vo cU cV N T S
    · exact twice_odd_deep_upper_three_impossible v u l vo uo cV cU (by omega) N T S
  · subst l
    simp only [zero_add,pow_one] at N T S
    by_cases J : k=0
    · subst k
      simp only [zero_add,pow_one] at N T S
      exact twice_odd_exact_three_cores_impossible u v uo vo cU cV N T S
    · exact twice_odd_deep_lower_three_impossible u v k uo vo cU cV (by omega) N T S


-- GlobalDeficitTwiceOddThreeResidue
private theorem three_alt_sum (p k : ℕ) (H : p%3=2) :
    (∑ j ∈ Finset.range (2*k),p^j)%3=0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    rw [Nat.add_assoc,show p^(2*k)+p^(2*k+1)=p^(2*k)*(1+p) by rw [pow_succ,Nat.mul_add,Nat.mul_one]]
    have P : 3 ∣ 1+p := by omega
    have Q := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right P (p^(2*k)))
    rw [Nat.add_mod,ih,Q]

private theorem sigma_pp_mul (p k a : ℕ) (hp : p.Prime) (ha : ¬p∣a) (hk : k ≠ 0) :
    sg (p^k*a)=sg (p^k)*sg a :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_pow_left_iff (by omega : 0 < k) p a).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 ha))

private theorem sigma_pp_mod_three_of_two (p k : ℕ) (hp : p.Prime) (PH : p%3=2) (K : k%2=1) :
    sg (p^k)%3=0 := by
  unfold sg
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,show k+1=2*((k+1)/2) by omega]
  exact three_alt_sum p _ PH

private theorem pow_mod_three_even (p k : ℕ) (PH : p%3=2) (K : k%2=0) :
    p^k%3=1 := by
  have E : k=2*(k/2) := by omega
  calc p^k%3 = ((p^2)^(k/2))%3 := by conv_lhs => rw [E,pow_mul]
       _ = 1 := by
         rw [Nat.pow_mod (p^2),Nat.pow_mod p,PH]
         norm_num

theorem sig_three_zero_of_self_two (n : ℕ) (N : n%3=2) : sg n%3=0 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => omega
  | prime_pow_mul a p k hp ha hk ih =>
    rw [sigma_pp_mul p k a hp ha (by omega)]
    by_cases A : a%3=2
    · have X := ih A
      rw [Nat.mul_mod, X, mul_zero,Nat.zero_mod]
    · have R : p^k%3=2 := by
        have E := Nat.mul_mod (p^k) a 3
        rw [N] at E
        have A1 : a%3=1 := by
          by_contra C
          have A0 : a%3=0 := by omega
          simp [A0] at E
        rw [A1,mul_one,Nat.mod_mod] at E
        exact E.symm
      have P : p%3=2 := by
        by_contra C
        have F : p%3=0 ∨ p%3=1 := by omega
        rcases F with F|F
        · rw [Nat.pow_mod p,F,zero_pow (by omega : k ≠ 0)] at R
          norm_num at R
        · rw [Nat.pow_mod p,F,one_pow] at R
          norm_num at R
      have K : k%2=1 := by
        by_contra C
        have W := pow_mod_three_even p k P (by omega)
        omega
      rw [Nat.mul_mod, sigma_pp_mod_three_of_two p k hp P K, zero_mul,Nat.zero_mod]

theorem sigma_mod_three_zero_of_phi_nonzero_and_even (n : ℕ)
    (N : n%3 ≠ 0) (O : n%2=1) (T : n.totient%3 ≠ 0) (S : sg n%2=0) :
    sg n%3=0 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have H : sg 1=1 := by decide
    omega
  | prime_pow_mul a p k hp ha hk ih =>
    have C : (p^k).Coprime a :=
      (Nat.coprime_pow_left_iff (by omega : 0 < k) p a).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 ha)
    have am (m : ℕ) (H : (p^k*a)%m ≠ 0) : a%m ≠ 0 := by
      intro A
      rw [Nat.mul_mod,A,mul_zero,Nat.zero_mod] at H
      exact H rfl
    have pm (m : ℕ) (H : (p^k*a)%m ≠ 0) : p%m ≠ 0 := by
      intro A
      rw [Nat.mul_mod,Nat.pow_mod p,A,zero_pow (by omega : k ≠ 0),Nat.zero_mod,zero_mul,Nat.zero_mod] at H
      exact H rfl
    have a3 := am 3 N
    have a2 : a%2=1 := by have := am 2 (by omega); omega
    have p2 : p%2=1 := by have := pm 2 (by omega); omega
    have p3 := pm 3 N
    rw [Nat.totient_mul C] at T
    have AT : a.totient%3 ≠ 0 := by
      intro E
      rw [Nat.mul_mod,E,mul_zero,Nat.zero_mod] at T
      exact T rfl
    have P : p%3=2 := by
      by_contra H
      have P1 : p%3=1 := by omega
      have R : (p-1)%3=0 := by have := hp.two_le; omega
      rw [Nat.totient_prime_pow hp (by omega),Nat.mul_assoc,Nat.mul_mod,
        Nat.mul_mod (p-1),R,zero_mul,Nat.zero_mod,mul_zero,Nat.zero_mod] at T
      exact T rfl
    rw [sigma_pp_mul p k a hp ha (by omega)] at S ⊢
    by_cases A : sg a%2=0
    · rw [Nat.mul_mod, ih a3 a2 AT A, mul_zero,Nat.zero_mod]
    · have K : k%2=1 := by
        have J : sg (p^k)%2=(k+1)%2 := by
          unfold sg
          rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,sigma_mod_two_odd_power p (k+1) p2]
        rw [Nat.mul_mod, show sg a%2=1 by omega, mul_one,Nat.mod_mod,J] at S
        omega
      rw [Nat.mul_mod,sigma_pp_mod_three_of_two p k hp P K,zero_mul,Nat.zero_mod]

theorem twice_odd_cores_one_mod_three_and_phi_zero (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12) :
    a%3=1 ∧ b%3=1 ∧ a.totient%3=0 ∧ b.totient%3=0 := by
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  obtain ⟨EA,EB⟩ := twice_odd_core_sigma_even a b ha hb N T S
  have A0 : a%3 ≠ 0 := by
    intro H
    exact twice_odd_multiple_three_impossible a b ha hb (Nat.dvd_of_mod_eq_zero H) N T S
  have A2 : a%3 ≠ 2 := by
    intro H
    have RA := sig_three_zero_of_self_two a H
    have RB := sig_three_zero_of_self_two b (by omega)
    omega
  have A1 : a%3=1 := by omega
  have B1 : b%3=1 := by omega
  have F : a.totient%3=0 := by
    by_contra G
    have A := sigma_mod_three_zero_of_phi_nonzero_and_even a A0 ha G EA
    have B := sigma_mod_three_zero_of_phi_nonzero_and_even b (by omega) hb (by omega) EB
    omega
  exact ⟨A1,B1,F,by omega⟩

theorem twice_odd_cores_coprime (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12) : a.Coprime b := by
  obtain ⟨A,_,_,_⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N T S
  have B : b=a+6 := by omega
  rw [B, Nat.add_comm a 6, Nat.coprime_add_self_right]
  have C : a%6=1 := by omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm a 6,Nat.gcd_rec,C]
  try decide


-- GlobalDeficitTwiceOddPhiGcd
theorem odd_core_low_totient_two_prime_powers (n : ℕ) (O : n%2=1) (T : n.totient%8=4)
    (P : ∀ p e : ℕ, p.Prime → 0 < e → n ≠ p^e) :
    ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%4=3 ∧ q%4=3 ∧
      0 < i ∧ 0 < j ∧ n=p^i*q^j := by
  have N : n ≠ 1 := by rintro rfl; simp at T
  have N0 : n ≠ 0 := by omega
  obtain ⟨p,hp,D⟩ := Nat.exists_prime_and_dvd N
  let i := n.factorization p
  have I : 0 < i := hp.factorization_pos_of_dvd N0 D
  obtain ⟨v,E,C⟩ := full_prime_power_unitary n p N0 hp
  change n=p^i*v at E
  change Nat.Coprime (p^i) v at C
  have V1 : v ≠ 1 := by
    rintro rfl
    simp at E
    exact P p i hp I E
  have M := Nat.mul_mod (p^i) v 2
  rw [←E,O] at M
  have V2 : v%2=1 := by
    by_contra F
    rw [show v%2=0 by omega,mul_zero,Nat.zero_mod] at M
    contradiction
  have O2 : p%2=1 := by
    by_contra H
    rw [Nat.pow_mod p,show p%2=0 by omega,zero_pow (by omega : i ≠ 0),Nat.zero_mod,zero_mul,Nat.zero_mod] at M
    contradiction
  have L : (p^i).totient=p^(i-1)*(p-1) := Nat.totient_prime_pow hp I
  have PE : Even ((p^i).totient) := by
    apply Nat.totient_even
    have X := Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega)
    rw [pow_one] at X
    have := hp.two_le
    omega
  have VE := Nat.totient_even (show 2 < v by omega)
  have TT : n.totient=(p^i).totient*v.totient := by conv_lhs => rw [E,Nat.totient_mul C]
  rw [TT] at T
  obtain ⟨x,X⟩ := PE
  obtain ⟨y,Y⟩ := VE
  have PM : (p^i).totient%4=2 := by
    by_contra H
    have F : (p^i).totient%4=0 := by omega
    obtain ⟨j,J⟩ := Nat.dvd_of_mod_eq_zero F
    have K : (p^i).totient*v.totient=8*(j*y) := by rw [J,Y]; ring
    omega
  have VM : v.totient%4=2 := by
    by_contra H
    have F : v.totient%4=0 := by omega
    obtain ⟨j,J⟩ := Nat.dvd_of_mod_eq_zero F
    have K : (p^i).totient*v.totient=8*(j*x) := by rw [J,X]; ring
    omega
  have P4 : p%4=3 := by
    by_contra H
    have W : (p-1)%4=0 := by have := hp.two_le; omega
    rw [L,Nat.mul_mod,W,mul_zero,Nat.zero_mod] at PM
    contradiction
  obtain ⟨q,j,hq,Q4,J,F⟩ := odd_totient_two_exact_prime_power v V2 VM
  have PQ : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega))
      (F ▸ dvd_pow_self p (by omega)))
  exact ⟨p,q,i,j,hp,hq,PQ,P4,Q4,I,J,E.trans (by rw [F])⟩


-- GlobalDeficitTwiceOddPhiLowOne
private theorem residue_three_power_four_TwiceOddPhiLowOne (p e : ℕ) (H : p%4=3) :
    p^e%4=(if e%2=0 then 1 else 3) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih,H]
    by_cases J : e%2=0
    · simp [J,show (e+1)%2 ≠ 0 by omega]
    · simp [J,show (e+1)%2=0 by omega]

theorem low_totient_one_core_congruences (x p q i j : ℕ)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (P4 : p%4=3) (Q4 : q%4=3)
    (I : 0 < i) (J : 0 < j) (X : x=p^i*q^j)
    (A4 : x%4=1) (A3 : x%3=1) (F : x.totient%3=0) (S : sg x%2=0) :
    i%2=1 ∧ j%2=1 ∧ p%12=7 ∧ q%12=7 ∧ 9∣x.totient ∧ 16∣sg x := by
  have C : (p^i).Coprime (q^j) := (P.coprime_iff_not_dvd.mpr
    (by intro D; exact PQ ((Nat.prime_dvd_prime_iff_eq P Q).mp D))).pow_left i |>.pow_right j
  have M := Nat.mul_mod (p^i) (q^j) 4
  rw [←X,A4,residue_three_power_four_TwiceOddPhiLowOne _ _ P4,residue_three_power_four_TwiceOddPhiLowOne _ _ Q4] at M
  have PP (r e : ℕ) (R : r.Prime) (R2 : r%2=1) :
      sg (r^e)%2=(e+1)%2 := by
    unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow R,sigma_mod_two_odd_power _ _ R2]
  have E : sg x=sg (p^i)*sg (q^j) := by
    rw [X]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  rw [E,Nat.mul_mod,PP p i P (by omega),PP q j Q (by omega)] at S
  have hiOdd : i%2=1 := by
    by_contra H
    have H0 : i%2=0 := by omega
    by_cases W : j%2=0
    · rw [show (i+1)%2=1 by omega,show (j+1)%2=1 by omega] at S
      contradiction
    · simp [H0,W] at M
  have JO : j%2=1 := by
    by_contra H
    simp [show i%2 ≠ 0 by omega,show j%2=0 by omega] at M
  have N := Nat.mul_mod (p^i) (q^j) 3
  rw [←X,A3,Nat.pow_mod p,Nat.pow_mod q] at N
  have NP : p%3 ≠ 0 := by intro H; simp [H,zero_pow (by omega : i ≠ 0)] at N
  have NQ : q%3 ≠ 0 := by intro H; simp [H,zero_pow (by omega : j ≠ 0)] at N
  have two_odd (e : ℕ) (O : e%2=1) : (2:ℕ)^e%3=2 := by
    have E : e=2*(e/2)+1 := by omega
    conv_lhs => rw [E,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (2^2)]
    norm_num
  have W : p%3=1 ∧ q%3=1 := by
    have P3 : p%3=1 ∨ p%3=2 := by omega
    have Q3 : q%3=1 ∨ q%3=2 := by omega
    rcases P3 with PH|PH <;> rcases Q3 with QH|QH
    · exact ⟨PH,QH⟩
    · norm_num [PH,QH,two_odd j JO] at N
    · norm_num [PH,QH,two_odd i hiOdd] at N
    · have R : x.totient=(p^(i-1)*(p-1))*(q^(j-1)*(q-1)) := by
        rw [X,Nat.totient_mul C,Nat.totient_prime_pow P I,Nat.totient_prime_pow Q J]
      have A : (p-1)%3=1 := by have := P.two_le; omega
      have B : (q-1)%3=1 := by have := Q.two_le; omega
      have D : 3 ∣ x.totient := Nat.dvd_of_mod_eq_zero F
      rw [R] at D
      have K : Nat.Prime 3 := by decide
      have np (r e : ℕ) (H : r%3=2) (M : (r-1)%3=1) :
          ¬3 ∣ r^(e-1)*(r-1) := by
        intro L
        rcases K.dvd_mul.mp L with L|L
        · have := Nat.mod_eq_zero_of_dvd (K.dvd_of_dvd_pow L)
          omega
        · have := Nat.mod_eq_zero_of_dvd L
          omega
      exact False.elim ((K.dvd_mul.mp D).elim (np p i PH A) (np q j QH B))
  have Dp : 3∣(p^i).totient := by
    rw [Nat.totient_prime_pow P I]
    exact dvd_mul_of_dvd_right (by have := P.two_le; omega : 3∣p-1) _
  have Dq : 3∣(q^j).totient := by
    rw [Nat.totient_prime_pow Q J]
    exact dvd_mul_of_dvd_right (by have := Q.two_le; omega : 3∣q-1) _
  have Bp := weighted_two_divides_sigma_prime_pow p i P (by omega)
  have Bq := weighted_two_divides_sigma_prime_pow q j Q (by omega)
  simp [oddExponentWeight,hiOdd,JO,P4,Q4] at Bp Bq
  refine ⟨hiOdd,JO,by omega,by omega,?_,?_⟩
  · rw [X,Nat.totient_mul C]
    exact Nat.mul_dvd_mul Dp Dq
  · rw [E]
    exact Nat.mul_dvd_mul Bp Bq

theorem twice_odd_short_one_forces_partner_square_core (a b x y : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12)
    (XY : (x=a ∧ y=b) ∨ (x=b ∧ y=a))
    (X4 : x%4=1) (XT : x.totient%8=4) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%12=7 ∧ q%12=7 ∧ i%2=1 ∧ j%2=1 ∧ x=p^i*q^j) ∧
    y.totient%9 ≠ 0 ∧ sg y%8=4 ∧
      ∃ r u : ℕ, r.Prime ∧ (r%72=43 ∨ r%72=67) ∧ y.factorization r%4=1 ∧ y=r*u^2 := by
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  obtain ⟨A3,B3,AT,BT⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N T S
  obtain ⟨AS,BS⟩ := twice_odd_core_sigma_even a b ha hb N T S
  have XO : x%2=1 := by omega
  have XP (p e : ℕ) (P : p.Prime) (E : 0 < e) : x ≠ p^e := by
    intro H
    rcases XY with L|L
    · rw [L.1] at H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      rw [H] at ha N T S
      exact twice_odd_lower_core_not_prime_power b p k P ha hb N T S
    · rw [L.1] at H
      rw [H] at hb N T S
      exact twice_odd_upper_core_not_prime_power a p e P E ha hb N T S
  obtain ⟨p,q,i,j,P,Q,PQ,P4,Q4,I,J,X⟩ := odd_core_low_totient_two_prime_powers x XO XT XP
  have X3 : x%3=1 := by rcases XY with L|L <;> rw [L.1] <;> assumption
  have Y3 : y%3=1 := by rcases XY with L|L <;> rw [L.2] <;> assumption
  have Xphi : x.totient%3=0 := by rcases XY with L|L <;> rw [L.1] <;> assumption
  have Xsig : sg x%2=0 := by rcases XY with L|L <;> rw [L.1] <;> assumption
  obtain ⟨hiOdd,JO,P12,Q12,F,D⟩ := low_totient_one_core_congruences x p q i j P Q PQ P4 Q4 I J X X4 X3 Xphi Xsig
  have Y4 : y%4=3 := by omega
  have YS : sg y%8=4 := by rcases XY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have YT : y.totient%9 ≠ 0 := by rcases XY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨r,u,R,R8,RE,Y⟩ := sigma_four_three_exact_square_form y Y4 YS
  have R3 : r%3=1 := by
    rw [Y,Nat.mul_mod,Nat.pow_mod u] at Y3
    have U : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases U with U|U|U <;> norm_num [U] at Y3
    all_goals omega
  have R9 : r%9 ≠ 1 := by
    intro W
    have D : 9 ∣ r.totient := by rw [Nat.totient_prime R]; have := R.two_le; omega
    have RY : r∣y := by rw [Y]; exact dvd_mul_right r _
    exact YT (Nat.mod_eq_zero_of_dvd (D.trans (Nat.totient_dvd_of_dvd RY)))
  exact ⟨⟨p,q,i,j,P,Q,PQ,P12,Q12,hiOdd,JO,X⟩,YT,YS,⟨r,u,R,by omega,RE,Y⟩⟩


-- GlobalDeficitTwiceOddPhiLowThree
private theorem residue_three_power_four_TwiceOddPhiLowThree (p e : ℕ) (H : p%4=3) :
    p^e%4=(if e%2=0 then 1 else 3) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih,H]
    by_cases J : e%2=0
    · simp [J,show (e+1)%2 ≠ 0 by omega]
    · simp [J,show (e+1)%2=0 by omega]

private theorem mod_three_odd_even_power_pair (p q i j : ℕ)
    (I : i%2=1) (J : j%2=0) (Jp : 0 < j) (M : (p^i*q^j)%3=1) : p%3=1 ∧ q%3 ≠ 0 := by
  rw [Nat.mul_mod,Nat.pow_mod p,Nat.pow_mod q] at M
  have P0 : p%3 ≠ 0 := by intro H; simp [H,zero_pow (by omega : i ≠ 0)] at M
  have Q0 : q%3 ≠ 0 := by intro H; simp [H,zero_pow (by omega : j ≠ 0)] at M
  have P : p%3=1 := by
    by_contra H
    have H2 : p%3=2 := by omega
    have F : (2:ℕ)^i%3=2 := by
      conv_lhs => rw [show i=2*(i/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (2^2)]
      norm_num
    have L : (q%3)^j%3=1 := by
      have W : q%3=1 ∨ q%3=2 := by omega
      rcases W with W|W
      · simp [W]
      · rw [W]
        conv_lhs => rw [show j=2*(j/2) by omega,pow_mul,Nat.pow_mod (2^2)]
        norm_num
    rw [H2,F,L] at M
    contradiction
  exact ⟨P,Q0⟩

theorem low_totient_three_core_shape (x : ℕ) (X4 : x%4=3) (X3 : x%3=1) (XT : x.totient%8=4)
    (XP : ∀ p e : ℕ, p.Prime → 0 < e → x ≠ p^e) :
    ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%12=7 ∧ (q%12=7 ∨ q%12=11) ∧
      i%2=1 ∧ 0 < j ∧ j%2=0 ∧ x=p^i*q^j := by
  obtain ⟨p,q,i,j,P,Q,PQ,P4,Q4,I,J,X⟩ := odd_core_low_totient_two_prime_powers x (by omega) XT XP
  have M := Nat.mul_mod (p^i) (q^j) 4
  rw [←X,X4,residue_three_power_four_TwiceOddPhiLowThree _ _ P4,residue_three_power_four_TwiceOddPhiLowThree _ _ Q4] at M
  rw [X] at X3
  by_cases C : i%2=0
  · have H : j%2=1 := by by_contra H; simp [C,show j%2=0 by omega] at M
    rw [mul_comm] at X3
    obtain ⟨Q3,P3⟩ := mod_three_odd_even_power_pair q p j i H C I X3
    exact ⟨q,p,j,i,Q,P,PQ.symm,by omega,by omega,H,I,C,X.trans (mul_comm _ _)⟩
  · have H : j%2=0 := by by_contra H; simp [C,H] at M
    obtain ⟨P3,Q3⟩ := mod_three_odd_even_power_pair p q i j (by omega) H J X3
    exact ⟨p,q,i,j,P,Q,PQ,by omega,by omega,by omega,J,H,X⟩

theorem twice_odd_short_three_dyadic_split (a b x y : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12)
    (XY : (x=a ∧ y=b) ∨ (x=b ∧ y=a))
    (X4 : x%4=3) (XT : x.totient%8=4) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%12=7 ∧ (q%12=7 ∨ q%12=11) ∧
      i%2=1 ∧ 0 < j ∧ j%2=0 ∧ x=p^i*q^j) ∧
    ((sg x%8=4 ∧ sg y%8=0 ∧
        ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%24=19 ∧
          (q%12=7 ∨ q%12=11) ∧ 0 < j ∧ x=p^(4*i+1)*q^(2*j)) ∨
     (sg y%8=4 ∧ sg x%8=0 ∧
        0 < (oddExponentPrimes y).card ∧ (oddExponentPrimes y).card ≤ 2 ∧
        ∀ q∈oddExponentPrimes y, q%4=1)) := by
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  obtain ⟨A3,B3,_,_⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N T S
  have X3 : x%3=1 := by omega
  have Y4 : y%4=1 := by omega
  have XP (p e : ℕ) (P : p.Prime) (E : 0 < e) : x ≠ p^e := by
    intro H
    rcases XY with L|L
    · rw [L.1] at H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      rw [H] at ha N T S
      exact twice_odd_lower_core_not_prime_power b p k P ha hb N T S
    · rw [L.1] at H
      rw [H] at hb N T S
      exact twice_odd_upper_core_not_prime_power a p e P E ha hb N T S
  refine ⟨low_totient_three_core_shape x X4 X3 XT XP,?_⟩
  have W := twice_odd_weight_obstruction a b ha hb N T S
  have D : (sg x%8=4 ∧ sg y%8=0) ∨ (sg y%8=4 ∧ sg x%8=0) := by
    rcases XY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases W with W|W <;> omega
  rcases D with ⟨A,B⟩|⟨A,B⟩
  · left
    obtain ⟨p,q,i,j,P,Q,PQ,P8,Q4,J,X⟩ := simultaneous_sparse_sigma_phi x X4 A XT
    have M : (p^(4*i+1)*q^(2*j))%3=1 := by rw [←X]; exact X3
    obtain ⟨P3,Q3⟩ := mod_three_odd_even_power_pair p q _ _ (by omega) (by omega) (by omega) M
    exact ⟨A,B,p,q,i,j,P,Q,PQ,by omega,by omega,J,X⟩
  · right
    obtain ⟨L,U⟩ := odd_core_sigma_four_small_support y Y4 A
    exact ⟨A,B,L,U,odd_core_sigma_four_no_special_prime y Y4 A⟩


-- GlobalDeficitTwiceOddPowerImbalance
theorem product_defect_mul_coprime (a b : ℕ) (C : a.Coprime b) :
    productDefect (a*b)=(a:ℤ)^2*productDefect b+(b:ℤ)^2*productDefect a-
      productDefect a*productDefect b := by
  unfold productDefect sg
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C,Nat.totient_mul C]
  push_cast
  ring

theorem twice_odd_exact_product_defect_drop (a b : ℕ) (a1 : 1 < a)
    (N : b=a+6) (T : b.totient=a.totient+12) (S : sg b=sg a+4) :
    productDefect b+4*(a:ℤ) < productDefect a := by
  have H := upper_pos a a1
  unfold upperDefect at H
  have NY : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast N
  have TY : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast T
  have SY : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast S
  have E := (small_defect_classification a).1
  unfold defect at E
  unfold productDefect
  rw [NY,TY,SY]
  nlinarith only [H,E]


-- GlobalDeficitProductCauchy
private def cauchyPrimeWeight (n : ℕ) : ℤ := ∑ p ∈ n.primeFactors, (p:ℤ)^(n.factorization p-1)

private theorem cauchyPrimeWeight_nonneg (n : ℕ) : 0 ≤ cauchyPrimeWeight n :=
  Finset.sum_nonneg fun p _ => by positivity

private theorem weighted_two_sum (A B C D k l : ℤ)
    (K : 0 ≤ k) (L : 0 ≤ l) (C0 : 0 ≤ C) (D0 : 0 ≤ D)
    (HC : A^2 ≤ k*C) (HD : B^2 ≤ l*D) :
    (A+B)^2 ≤ (k+l)*(C+D) := by
  by_cases Hk : k=0
  · subst k
    have A0 : A=0 := by nlinarith only [HC,sq_nonneg A]
    subst A
    have W := mul_nonneg L C0
    nlinarith only [HD,W]
  by_cases Hl : l=0
  · subst l
    have B0 : B=0 := by nlinarith only [HD,sq_nonneg B]
    subst B
    have W := mul_nonneg K D0
    nlinarith only [HC,W]
  have F : 0 < k*l := mul_pos (by omega) (by omega)
  have W1 := mul_le_mul_of_nonneg_left HC (mul_nonneg L (show 0 ≤ k+l by omega))
  have W2 := mul_le_mul_of_nonneg_left HD (mul_nonneg K (show 0 ≤ k+l by omega))
  have W3 := sq_nonneg (l*A-k*B)
  have H : k*l*(A+B)^2 ≤ k*l*((k+l)*(C+D)) := by nlinarith only [W1,W2,W3]
  by_contra! R
  exact (not_lt_of_ge H) (mul_lt_mul_of_pos_left R F)

theorem cauchy_weight_prime_insert (a p j : ℕ) (P : p.Prime) (H : ¬p∣a) :
    cauchyPrimeWeight (p^(j+1)*a)=cauchyPrimeWeight a+(p:ℤ)^j := by
  have C : (p^(j+1)).Coprime a := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < j+1),Nat.Prime.coprime_iff_not_dvd P]
    exact H
  have F : (p^(j+1)*a).primeFactors=insert p a.primeFactors := by
    rw [C.primeFactors_mul,Nat.primeFactors_prime_pow (by omega : j+1 ≠ 0) P,Finset.singleton_union]
  have A0 : a ≠ 0 := by intro I; subst a; exact H (dvd_zero _)
  have J0 : p^(j+1) ≠ 0 := pow_ne_zero _ P.ne_zero
  have PA : p∉a.primeFactors := fun h => H (Nat.dvd_of_mem_primeFactors h)
  have PE : a.factorization p=0 := by
    by_contra! M
    have K := (P.dvd_iff_one_le_factorization A0).mpr (by omega : 1 ≤ a.factorization p)
    exact H K
  unfold cauchyPrimeWeight
  rw [F,Finset.sum_insert PA,Nat.factorization_mul J0 A0]
  have E : ((p^(j+1)).factorization+a.factorization) p - 1 = j := by
    rw [Finsupp.add_apply,Nat.factorization_pow_self P,PE,add_zero,Nat.add_sub_cancel]
  rw [E,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have NE : q ≠ p := by
    intro I
    subst q
    exact PA hq
  have Z : (p^(j+1)).factorization q=0 := by
    rw [P.factorization_pow]
    simp [Ne.symm NE]
  rw [Finsupp.add_apply,Z,zero_add]

theorem lower_defect_sq_le_weight_product_defect (n : ℕ) :
    lowerDefect n^2 ≤ cauchyPrimeWeight n*productDefect n := by
  induction n using Nat.recOnPrimePow with
  | zero => norm_num [lowerDefect,cauchyPrimeWeight,productDefect,sg]
  | one => norm_num [lowerDefect,cauchyPrimeWeight,productDefect,sg]
  | prime_pow_mul a p k hp ha hk ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [Nat.add_comm 1 j,cauchy_weight_prime_insert a p j hp ha]
    let b := p^(j+1)
    have C : b.Coprime a := by
      change (p^(j+1)).Coprime a
      rw [Nat.coprime_pow_left_iff (by omega : 0 < j+1),Nat.Prime.coprime_iff_not_dvd hp]
      exact ha
    have BQ : productDefect b=(p:ℤ)^j := product_defect_prime_power p j hp
    have BL : lowerDefect b=(p:ℤ)^j := lower_prime_power_weight p j hp
    let m : ℤ := (b.totient:ℤ)*(sg b:ℤ)
    have M0 : 0 ≤ m := by dsimp [m]; positivity
    have A0 := product_defect_nonneg a
    have B0 := product_defect_nonneg b
    have W : (b.totient:ℤ) ≤ sg b := by
      have W1 := lower_nonneg b
      have W2 := upper_ge_lower b
      unfold lowerDefect at W1
      unfold lowerDefect upperDefect at W2
      linarith only [W1,W2]
    have V : (b.totient:ℤ)^2 ≤ m := by
      have T := mul_le_mul_of_nonneg_left W (show 0 ≤ (b.totient:ℤ) by positivity)
      dsimp [m]
      nlinarith only [T]
    have C1 : ((b.totient:ℤ)*lowerDefect a)^2 ≤ cauchyPrimeWeight a*(m*productDefect a) := by
      have U := mul_le_mul_of_nonneg_left ih (sq_nonneg (b.totient:ℤ))
      have V' := mul_le_mul_of_nonneg_right V (mul_nonneg (cauchyPrimeWeight_nonneg a) A0)
      nlinarith only [U,V']
    have C2 : ((a:ℤ)*lowerDefect b)^2 ≤ (p:ℤ)^j*((a:ℤ)^2*productDefect b) := by
      rw [BL,BQ]
      ring_nf
      exact le_rfl
    have U := weighted_two_sum _ _ _ _ _ _ (cauchyPrimeWeight_nonneg a)
      (show 0 ≤ (p:ℤ)^j by positivity) (mul_nonneg M0 A0) (mul_nonneg (sq_nonneg _) B0) C1 C2
    have LL : lowerDefect (b*a)=(b.totient:ℤ)*lowerDefect a+(a:ℤ)*lowerDefect b := by
      unfold lowerDefect
      rw [Nat.totient_mul C]
      push_cast
      ring
    have QQ : productDefect (b*a)=m*productDefect a+(a:ℤ)^2*productDefect b := by
      unfold productDefect m sg
      rw [Nat.totient_mul C,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C]
      push_cast
      ring
    rwa [LL,QQ]

theorem squarefree_lower_defect_sq_le_card_product_defect (n : ℕ) (F : Squarefree n) :
    lowerDefect n^2 ≤ (n.primeFactors.card:ℤ)*productDefect n := by
  have H : cauchyPrimeWeight n=(n.primeFactors.card:ℤ) := by
    unfold cauchyPrimeWeight
    calc
      _ = ∑ _p ∈ n.primeFactors, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have E := (Nat.squarefree_iff_factorization_le_one F.ne_zero).mp F p
        rw [show n.factorization p-1=0 by omega,pow_zero]
      _ = _ := by simp
  rw [←H]
  exact lower_defect_sq_le_weight_product_defect n


-- GlobalDeficitTwiceOddReverseImbalance
theorem two_power_weighted_defect_bound (p q i j : ℕ)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (p7 : 7 ≤ p) (q11 : 11 ≤ q)
    (I : 0 < i) (J : 0 < j) :
    12*upperDefect (p^i*q^j)-4*lowerDefect (p^i*q^j) ≤ 3*((p^i*q^j:ℕ):ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let A : ℕ := p^(k+1)
  let B : ℕ := q^(l+1)
  have C : A.Coprime B := ((Nat.coprime_primes P Q).mpr PQ).pow_left _ |>.pow_right _
  have pa : (7:ℤ) ≤ p := by exact_mod_cast p7
  have qb : (11:ℤ) ≤ q := by exact_mod_cast q11
  have geometry (r k : ℕ) (R : r.Prime) (r5 : 5 ≤ r) :
      4*(r:ℤ)*sg (r^(k+1)) ≤ (4*(r:ℤ)+5)*((r^(k+1):ℕ):ℤ) := by
    have H := upper_prime_power_at_most_five_fourths r k R r5
    unfold upperDefect at H
    have W := mul_le_mul_of_nonneg_left H (show 0 ≤ (r:ℤ) by positivity)
    have E : (((r^(k+1):ℕ):ℤ))=(r:ℤ)*(r:ℤ)^k := by push_cast; rw [pow_succ']
    rw [show (r:ℤ)*(5*(r:ℤ)^k)=5*((r^(k+1):ℕ):ℤ) by rw [E]; ring] at W
    nlinarith only [W]
  have F := mul_le_mul (geometry p k P (by omega)) (geometry q l Q (by omega))
      (show 0 ≤ 4*(q:ℤ)*sg B by positivity) (show 0 ≤ (4*(p:ℤ)+5)*(A:ℤ) by positivity)
  have SIG : sg (A*B)=sg A*sg B := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  have U : 16*(p:ℤ)*q*upperDefect (A*B) ≤ (20*((p:ℤ)+q)+25)*(A:ℤ)*B := by
    unfold upperDefect
    rw [SIG]
    push_cast
    change 4*(p:ℤ)*sg A*(4*(q:ℤ)*sg B) ≤ (4*(p:ℤ)+5)*(A:ℤ)*((4*(q:ℤ)+5)*(B:ℤ)) at F
    nlinarith only [F]
  have lower (r k : ℕ) (R : r.Prime) :
      (r:ℤ)*(r^(k+1):ℕ).totient=((r:ℤ)-1)*((r^(k+1):ℕ):ℤ) := by
    rw [Nat.totient_prime_pow_succ R]
    push_cast [Nat.cast_sub R.one_lt.le]
    rw [pow_succ']
    ring
  have L : (p:ℤ)*q*lowerDefect (A*B)=((p:ℤ)+q-1)*(A:ℤ)*B := by
    unfold lowerDefect
    rw [Nat.totient_mul C]
    push_cast
    calc
      _ = (p:ℤ)*q*(A:ℤ)*B-((p:ℤ)*A.totient)*((q:ℤ)*B.totient) := by ring
      _ = _ := by
        change (p:ℤ)*q*(A:ℤ)*B-((p:ℤ)*(p^(k+1):ℕ).totient)*((q:ℤ)*(q^(l+1):ℕ).totient)=_
        rw [lower p k P,lower q l Q]
        change (p:ℤ)*q*(A:ℤ)*B-((p:ℤ)-1)*(A:ℤ)*(((q:ℤ)-1)*(B:ℤ))=_
        ring
  have G : 176*((p:ℤ)+q)+364 ≤ 48*(p:ℤ)*q := by
    have H := mul_nonneg (show 0 ≤ (p:ℤ)-7 by omega) (show 0 ≤ (q:ℤ)-11 by omega)
    nlinarith only [H,pa,qb]
  have Z := mul_le_mul_of_nonneg_right G (show 0 ≤ (A:ℤ)*(B:ℤ) by positivity)
  have SS : (16*(p:ℤ)*q)*(12*upperDefect (A*B)-4*lowerDefect (A*B)) ≤ 
      (16*(p:ℤ)*q)*(3*((A*B:ℕ):ℤ)) := by
    push_cast
    nlinarith only [U,L,Z]
  change 12*upperDefect (A*B)-4*lowerDefect (A*B) ≤ 3*((A*B:ℕ):ℤ)
  exact le_of_mul_le_mul_left SS (by positivity)

theorem twice_odd_upper_two_powers_defect_gap (a b p q i j : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (p7 : 7 ≤ p) (q11 : 11 ≤ q)
    (I : 0 < i) (J : 0 < j) (B : b=p^i*q^j) :
    productDefect a-productDefect b < 7*(b:ℤ) := by
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  have NY : (a:ℤ)=(b:ℤ)-6 := by
    have H : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast DN
    omega
  have TY : (a.totient:ℤ)=(b.totient:ℤ)-12 := by
    have H : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast DT
    omega
  have SY : (sg a:ℤ)=(sg b:ℤ)-4 := by
    have H : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast DS
    omega
  have F := two_power_weighted_defect_bound p q i j P Q PQ p7 q11 I J
  rw [←B] at F
  unfold productDefect upperDefect lowerDefect at *
  rw [NY,TY,SY]
  nlinarith only [F]


-- GlobalDeficitTwiceOddSquarefree
private theorem sigma_prime (p : ℕ) (hp : p.Prime) : sg p=p+1 := by
  simpa [sg,pow_one,Finset.sum_range_succ,Nat.add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp)

private theorem odd_factor_odd (n p : ℕ) (hn : n%2=1) (hp : p∣n) : p%2=1 := by
  by_contra H
  have E : p%2=0 := by omega
  have H' := (Nat.dvd_of_mod_eq_zero E).trans hp
  have := Nat.mod_eq_zero_of_dvd H'
  omega

theorem squarefree_odd_both_pow_two_dvd (n : ℕ) (hs : Squarefree n) (ho : n%2=1) :
    2^n.primeFactors.card ∣ n.totient ∧ 2^n.primeFactors.card ∣ sg n := by
  have P (p : ℕ) (hp : p∈n.primeFactors) : p%2=1 :=
    odd_factor_odd n p ho (Nat.dvd_of_mem_primeFactors hp)
  constructor
  · rw [Nat.totient_eq_prod_factorization hs.ne_zero]
    change _ ∣ ∏ p ∈ n.primeFactors, p^(n.factorization p-1)*(p-1)
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have H := P p hp
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (p-1)%2=0)) _
  · unfold sg
    rw [← ArithmeticFunction.isMultiplicative_sigma.prod_primeFactors hs,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [show (ArithmeticFunction.sigma 1) p=p+1 from sigma_prime p (Nat.prime_of_mem_primeFactors hp)]
    exact Nat.dvd_of_mod_eq_zero (by have := P p hp; omega)


-- GlobalDeficitTwiceOddSquarefreePartner
theorem squarefree_odd_threefree_phi_sigma_product (n : ℕ)
    (F : Squarefree n) (O : n%2=1) (T : n%3=1) :
    24^n.primeFactors.card ∣ n.totient*sg n := by
  rw [Nat.totient_eq_prod_factorization F.ne_zero,Nat.prod_factorization_eq_prod_primeFactors]
  unfold sg
  rw [←ArithmeticFunction.isMultiplicative_sigma.prod_primeFactors F,←Finset.prod_mul_distrib,
    ←Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have P := Nat.prime_of_mem_primeFactors hp
  have DP := Nat.dvd_of_mem_primeFactors hp
  have P2 : p%2=1 := by
    by_contra C
    have D := (Nat.dvd_of_mod_eq_zero (show p%2=0 by omega)).trans DP
    have := Nat.mod_eq_zero_of_dvd D
    omega
  have P3 : p%3 ≠ 0 := by
    intro C
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero C).trans DP)
    omega
  have SF := (Nat.squarefree_iff_factorization_le_one F.ne_zero).mp F p
  have Pos := P.factorization_pos_of_dvd F.ne_zero DP
  have E : n.factorization p=1 := by omega
  have G : ArithmeticFunction.sigma 1 p=p+1 := by
    simpa [pow_one,Finset.sum_range_succ,Nat.add_comm] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
  rw [E,G]
  simp only [Nat.sub_self,pow_zero,one_mul]
  have A : (p-1)%24=(p%24+23)%24 := by have := P.pos; omega
  have B : (p+1)%24=(p%24+1)%24 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_mod,A,B]
  have H2 : p%24%2=1 := by omega
  have H3 : p%24%3 ≠ 0 := by omega
  have H24 : p%24 < 24 := Nat.mod_lt p (by decide)
  generalize p%24=u at H2 H3 H24 ⊢
  interval_cases u <;> norm_num at *

private theorem core_squarefree_card_ge_three (a b y : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (T : (2*b).totient=(2*a).totient+12) (S : sg (2*b)=sg (2*a)+12)
    (Y : y=a ∨ y=b) (F : Squarefree y) : 3 ≤ y.primeFactors.card := by
  have D := twice_odd_lower_core_defect_at_least_four a b ha hb N T S
  have J := twice_odd_core_defect_jump a b ha hb N T S
  have DY : 4 ≤ defect y := by rcases Y with rfl|rfl <;> omega
  by_contra! L
  have E := Nat.prod_primeFactors_of_squarefree F
  have C : y.primeFactors.card=0 ∨ y.primeFactors.card=1 ∨ y.primeFactors.card=2 := by omega
  rcases C with C|C|C
  · rw [Finset.card_eq_zero.mp C,Finset.prod_empty] at E
    rw [←E] at DY
    norm_num [defect,sg] at DY
  · obtain ⟨p,ep⟩ := Finset.card_eq_one.mp C
    have P := Nat.prime_of_mem_primeFactors (show p∈y.primeFactors by simp [ep])
    rw [ep,Finset.prod_singleton] at E
    have G : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,Nat.add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [←E,defect,sg,G,Nat.totient_prime P] at DY
    have := P.two_le
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at DY
    omega
  · obtain ⟨p,q,H,ep⟩ := Finset.card_eq_two.mp C
    have P := Nat.prime_of_mem_primeFactors (show p∈y.primeFactors by simp [ep])
    have Q := Nat.prime_of_mem_primeFactors (show q∈y.primeFactors by simp [ep])
    rw [ep,Finset.prod_insert (by simpa using H),Finset.prod_singleton] at E
    rcases Y with YA|YB
    · rw [YA] at E
      exact twice_odd_smaller_core_not_two_primes a b p q ha hb N T S P Q E.symm
    · rw [YB] at E
      exact twice_odd_larger_core_not_two_primes a b p q ha hb N T S P Q E.symm

theorem twice_odd_squarefree_partner_shape (a b x y : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (T : (2*b).totient=(2*a).totient+12) (S : sg (2*b)=sg (2*a)+12)
    (XY : (x=a ∧ y=b) ∨ (x=b ∧ y=a)) (F : Squarefree y) :
    3 ≤ y.primeFactors.card ∧
    24^y.primeFactors.card ∣ y.totient*sg y ∧
    x.totient%8=4 ∧ sg x%8=4 ∧ x%4=3 ∧
    ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%24=19 ∧
      (q%12=7 ∨ q%12=11) ∧ 0 < j ∧ x=p^(4*i+1)*q^(2*j) := by
  have Y : y=a ∨ y=b := by omega
  have FY := core_squarefree_card_ge_three a b y ha hb N T S Y F
  have YO : y%2=1 := by omega
  obtain ⟨A3,B3,_,_⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N T S
  have Y3 : y%3=1 := by omega
  have DV : 8∣2^y.primeFactors.card := pow_dvd_pow 2 FY
  obtain ⟨YT,YS⟩ := squarefree_odd_both_pow_two_dvd y F YO
  have TY := Nat.mod_eq_zero_of_dvd (DV.trans YT)
  have SY := Nat.mod_eq_zero_of_dvd (DV.trans YS)
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  have XT : x.totient%8=4 := by rcases XY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have XS : sg x%8=4 := by rcases XY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have X4 : x%4=3 := by
    by_contra H
    have X1 : x%4=1 := by omega
    obtain ⟨_,_,C,_⟩ := twice_odd_short_one_forces_partner_square_core a b x y ha hb N T S XY X1 XT
    omega
  obtain ⟨_,D⟩ := twice_odd_short_three_dyadic_split a b x y ha hb N T S XY X4 XT
  refine ⟨FY,squarefree_odd_threefree_phi_sigma_product y F YO Y3,XT,XS,X4,?_⟩
  rcases D with ⟨_,_,E⟩|⟨E,_,_⟩
  · exact E
  · omega


-- GlobalDeficitTwiceOddSquarefreeCauchy
theorem twice_odd_lower_defect_jump (a b : ℕ) (N : b=a+6) (T : b.totient=a.totient+12) :
    lowerDefect b=lowerDefect a-6 := by
  have B : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast N
  have P : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast T
  unfold lowerDefect
  omega


-- GlobalDeficitSquarefreeProductGrowth
theorem squarefree_prime_product_defect_lower (n r : ℕ) (F : Squarefree n)
    (R : r∈n.primeFactors) : (n:ℤ)^2 ≤ (r:ℤ)^2*productDefect n := by
  obtain ⟨k,t,A,C,_⟩ := extract_specified_prime_power n r R
  have P := Nat.prime_of_mem_primeFactors R
  have K : k=0 := by
    by_contra H
    have D : r^2∣r^(k+1) := pow_dvd_pow r (by omega)
    have G : r*r∣n := by
      rw [←pow_two,A]
      exact dvd_mul_of_dvd_left D _
    exact (Nat.squarefree_iff_prime_squarefree.mp F r P) G
  subst k
  have G := product_defect_prime_power_complement r 0 t P C
  simp only [pow_zero,one_mul] at G
  have H := mul_le_mul_of_nonneg_left G (sq_nonneg (r:ℤ))
  rw [A]
  push_cast
  norm_num [pow_one]
  simpa only [zero_add,pow_one,mul_pow] using H


-- GlobalDeficitTwiceOddSquarefreeQuadraticSingleton
private theorem sixteen_linear_le_power (q t : ℕ) (Q : 7 ≤ q) :
    16*(t+2) ≤ q^(2*t+2) := by
  have B : 49 ≤ q^2 := Nat.pow_le_pow_left Q 2
  induction t with
  | zero => simpa using (show 32 ≤ 49 by decide).trans B
  | succ t ih =>
    have H := Nat.mul_le_mul ih (show 2 ≤ q^2 by omega)
    rw [←pow_add,show 2*t+2+2=2*(t+1)+2 by omega] at H
    exact (by omega : 16*(t+1+2) ≤ 16*(t+2)*2).trans H

private theorem twice_base_le_two_pow (q : ℕ) (Q : 2 ≤ q) : 2*q ≤ 2^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le Q
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,pow_succ]
    omega

theorem twice_odd_squarefree_even_power_quadratic_singleton_bound (a b n y p q k j : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (T : (2*b).totient=(2*a).totient+12) (S : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q)
    (J : 2 ≤ j) (E : k+1=2*j) (Q7 : 7 ≤ q) (L : 16*j*q^3 ≤ p^2)
    (B : n=p*q^(k+1)) (F : Squarefree y) (NY : (n=a ∧ y=b) ∨ (n=b ∧ y=a)) : False := by
  let w : ℕ := q^k
  let x : ℕ := q^(k+1)
  have K : 3 ≤ k := by omega
  let u : ℤ := (w:ℤ)*((q:ℤ)-1)
  let v : ℤ := sg x
  have P0 : (0:ℤ) < p := by exact_mod_cast P.pos
  have QZ : (7:ℤ) ≤ q := by exact_mod_cast Q7
  have w343 : 343 ≤ w := (Nat.pow_le_pow_left Q7 3).trans (Nat.pow_le_pow_right Q.pos K)
  have wq : q ≤ w := by simpa [w] using Nat.pow_le_pow_right Q.pos (show 1 ≤ k by omega)
  have W : (343:ℤ) ≤ w := by exact_mod_cast w343
  have WQ : (q:ℤ) ≤ w := by exact_mod_cast wq
  have X : (x:ℤ)=(w:ℤ)*q := by simp [x,w,pow_succ]
  have X0 : (0:ℤ) ≤ x := by positivity
  have AZ : (n:ℤ)=(p:ℤ)*x := by exact_mod_cast B
  have C : p.Coprime x := ((Nat.coprime_primes P Q).mpr PQ).pow_right _
  have tx : (x.totient:ℤ)=u := by
    change ((q^(k+1)).totient:ℤ)=u
    rw [Nat.totient_prime_pow Q (by omega : 0 < k+1)]
    simp [u,w,Nat.cast_sub Q.one_lt.le]
  have qx : productDefect x=(w:ℤ) := product_defect_prime_power q k Q
  have AB : u*v=(x:ℤ)^2-w := by
    unfold productDefect at qx
    change (x:ℤ)^2-v*(x.totient:ℤ)=(w:ℤ) at qx
    rw [tx] at qx
    nlinarith only [qx]
  have At : (n.totient:ℤ)=((p:ℤ)-1)*u := by
    rw [B,Nat.totient_mul C,Nat.totient_prime P]
    push_cast [Nat.cast_sub P.one_lt.le]
    rw [tx]
  have As : (sg n:ℤ)=((p:ℤ)+1)*v := by
    rw [B]
    change (ArithmeticFunction.sigma 1 (p*x):ℤ)=_
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C,
        ←pow_one p,ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P]
    norm_num [Finset.sum_range_succ,v,sg,add_comm]
  have qp : productDefect p=1 := by simpa using product_defect_prime_power p 0 P
  have qA : productDefect n=(w:ℤ)*((p:ℤ)^2-1)+(x:ℤ)^2 := by
    rw [B,product_defect_mul_coprime p x C,qx,qp]
    ring
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  have LZ : 16*(j:ℤ)*(q:ℤ)^3 ≤ (p:ℤ)^2 := by exact_mod_cast L
  have JZ : (2:ℤ) ≤ j := by exact_mod_cast J
  have pq7 : 7*(q:ℤ) ≤ p := by
    by_contra! h
    have H := pow_lt_pow_left₀ h P0.le (by decide : 2 ≠ 0)
    have C := mul_le_mul_of_nonneg_right JZ (show 0 ≤ (q:ℤ)^3 by positivity)
    have D := mul_le_mul_of_nonneg_right QZ (sq_nonneg (q:ℤ))
    nlinarith only [H,C,D,LZ]
  have p11 : 11 ≤ p := by omega
  have Qcap : productDefect y < productDefect n+7*(n:ℤ) := by
    rcases NY with ⟨Hn,Hy⟩|⟨Hn,Hy⟩
    · rw [Hn,Hy]
      have a1 : 1 < a := by have := Nat.totient_le b; omega
      have drop := twice_odd_exact_product_defect_drop a b a1 DN DT DS
      have H : (0:ℤ) ≤ a := by positivity
      omega
    · rw [Hn,Hy]
      have B0 : b=p*q^(k+1) := Hn ▸ B
      have B' : b=q^(k+1)*p^1 := by rw [B0,pow_one,mul_comm]
      have drop := twice_odd_upper_two_powers_defect_gap a b q p (k+1) 1 ha hb N T S Q P PQ.symm Q7 p11 (by omega) (by decide) B'
      omega
  have Lb : (w:ℤ)*p ≤ lowerDefect y := by
    have LL := twice_odd_lower_defect_jump a b DN DT
    have Lx : (w:ℤ)*p+6 ≤ lowerDefect n := by
      unfold lowerDefect
      rw [AZ,At,X]
      dsimp [u]
      have H := mul_le_mul_of_nonneg_right QZ (show 0 ≤ (w:ℤ) by omega)
      nlinarith only [H,W]
    rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have qpos : 0 ≤ productDefect y := product_defect_nonneg y
  have bound : productDefect y < 2*(w:ℤ)*(p:ℤ)^2+(q:ℤ)^2*(w:ℤ)^2 := by
    have H := mul_le_mul_of_nonneg_right pq7 (show 0 ≤ (p:ℤ)*w by positivity)
    have EQ : (x:ℤ)^2=(q:ℤ)^2*(w:ℤ)^2 := by rw [X,mul_pow,mul_comm]
    have EQ' : (n:ℤ)=(p:ℤ)*w*q := by rw [AZ,X]; ring
    nlinarith only [H,EQ,EQ',Qcap,qA,W]
  let m := 4*j*q
  have mZ : (m:ℤ)=4*(j:ℤ)*q := by push_cast [m]; ring
  have Mq : 4*(m:ℤ)*(q:ℤ)^2 ≤ (p:ℤ)^2 := by rw [mZ]; nlinarith only [LZ]
  have Mw : 4*(m:ℤ) ≤ w := by
    have h : 16*j ≤ q^(k-1) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le J
      rw [show k-1=2*t+2 by omega,add_comm 2 t]
      exact sixteen_linear_le_power q t Q7
    have g := Nat.mul_le_mul_left q h
    rw [←pow_succ',show k-1+1=k by omega] at g
    have G : 4*m ≤ w := by
      dsimp [m,w]
      calc
        _ = q*(16*j) := by ring
        _ ≤ _ := g
    exact_mod_cast G
  have m0 : (0:ℤ)< m := by rw [mZ]; positivity
  have cauchy := squarefree_lower_defect_sq_le_card_product_defect y F
  have G := pow_le_pow_left₀ (show 0 ≤ (w:ℤ)*p by positivity) Lb 2
  have count : m ≤ y.primeFactors.card := by
    by_contra! h
    have H : (y.primeFactors.card:ℤ) ≤ m := by omega
    have J := mul_le_mul_of_nonneg_right H qpos
    have J' := mul_lt_mul_of_pos_left bound m0
    have U := mul_le_mul_of_nonneg_right Mw (show 0 ≤ (w:ℤ)*(p:ℤ)^2 by positivity)
    have V := mul_le_mul_of_nonneg_right Mq (sq_nonneg (w:ℤ))
    nlinarith only [G,cauchy,J,J',U,V]
  have yo : y%2=1 := by rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  obtain ⟨D1,D2⟩ := squarefree_odd_both_pow_two_dvd y F yo
  have H := pow_dvd_pow 2 count
  have U1 : ((2:ℤ)^m)∣(y.totient:ℤ) := by exact_mod_cast H.trans D1
  have U2 : ((2:ℤ)^m)∣(sg y:ℤ) := by exact_mod_cast H.trans D2
  have divi := dvd_sub (dvd_mul_of_dvd_right U2 u) (dvd_mul_of_dvd_right U1 v)
  have Dg : ∃ c d : ℤ, -4 ≤ c ∧ c ≤ 4 ∧ -12 ≤ d ∧ d ≤ 12 ∧
      (sg y:ℤ)=((p:ℤ)+1)*v+c ∧ (y.totient:ℤ)=((p:ℤ)-1)*u+d := by
    have TS : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast DT
    have SS : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast DS
    rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨4,12,by decide,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨-4,-12,by decide,by decide,by decide,by decide,by omega,by omega⟩
  obtain ⟨c,d,C1,C2,Dl,Du,Sy,Ty⟩ := Dg
  rw [Sy,Ty,show u*(((p:ℤ)+1)*v+c)-v*(((p:ℤ)-1)*u+d)=2*(u*v)+u*c-v*d by ring] at divi
  have U : (12:ℤ) < u := by
    dsimp [u]
    have B := mul_le_mul_of_nonneg_left (show 6 ≤ (q:ℤ)-1 by omega) (show 0 ≤ (w:ℤ) by omega)
    nlinarith only [B,W]
  have Ux : u ≤ x := by dsimp [u]; rw [X]; nlinarith only [W]
  have Vx : (x:ℤ) ≤ v := by
    have X343 : (343:ℤ) ≤ x := by
      rw [X]
      have H := mul_le_mul_of_nonneg_right W (show 0 ≤ (q:ℤ) by omega)
      nlinarith only [H,QZ]
    have h := upper_pos x (show 1 < x by omega)
    exact (by unfold upperDefect at h; omega)
  have xbig : (343:ℤ) ≤ x := by
    rw [X]
    have H := mul_le_mul_of_nonneg_left QZ (show 0 ≤ (w:ℤ) by omega)
    nlinarith only [H,W]
  have UX : (x:ℤ) ≤ 2*u := by
    rw [X]
    dsimp [u]
    have H := mul_nonneg (show 0 ≤ (w:ℤ) by omega) (show 0 ≤ (q:ℤ)-2 by omega)
    nlinarith only [H]
  have V2 : v ≤ 2*(x:ℤ) := by
    have H := mul_le_mul_of_nonneg_right UX (show 0 ≤ v by omega)
    have I : (x:ℤ)*(v-2*x) ≤ 0 := by nlinarith only [H,AB,W]
    by_contra! h
    have J := mul_pos (show 0 < (x:ℤ) by omega) (show 0 < v-2*x by omega)
    omega
  have pos : 0 < 2*(u*v)+u*c-v*d := by
    have H := mul_pos (show 0 < u-12 by omega) (show 0 < v by omega)
    have I := mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ v-4 by omega)
    have K1 := mul_le_mul_of_nonneg_left C1 (show 0 ≤ u by omega)
    have K2 := mul_le_mul_of_nonneg_left Du (show 0 ≤ v by omega)
    nlinarith only [H,I,K1,K2]
  have small : 2*(u*v)+u*c-v*d < 3*(x:ℤ)^2 := by
    have H := mul_pos (show 0 < (x:ℤ)-28 by omega) (show 0 < (x:ℤ) by omega)
    have K1 := mul_le_mul_of_nonneg_left C2 (show 0 ≤ u by omega)
    have K2 := mul_le_mul_of_nonneg_left Dl (show 0 ≤ v by omega)
    nlinarith only [AB,H,K1,K2,Ux,V2,W]
  have E4 : (x:ℤ)^2=(q:ℤ)^(4*j) := by
    push_cast [x]
    rw [←pow_mul,show (k+1)*2=4*j by omega]
  have P2 : 2*(q:ℤ) ≤ (2:ℤ)^q := by exact_mod_cast twice_base_le_two_pow q (by omega)
  have PP := pow_le_pow_left₀ (show 0 ≤ 2*(q:ℤ) by positivity) P2 (4*j)
  rw [←pow_mul,mul_comm q (4*j),mul_pow] at PP
  have H16 : (16:ℤ) ≤ (2:ℤ)^(4*j) := by
    have h : 2^4 ≤ 2^(4*j) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
    exact_mod_cast h
  have U := mul_le_mul_of_nonneg_right H16 (show 0 ≤ (q:ℤ)^(4*j) by positivity)
  have C : (0:ℤ) < (q:ℤ)^(4*j) := by positivity
  have last : 2*(u*v)+u*c-v*d < (2:ℤ)^m := by
    rw [E4] at small
    change 2*(u*v)+u*c-v*d < (2:ℤ)^(4*j*q)
    nlinarith only [small,PP,U,C]
  exact (not_lt_of_ge (Int.le_of_dvd pos divi)) last


-- GlobalDeficitTwiceOddSquarefreeSingletonMinPrime
theorem twice_odd_squarefree_partner_min_prime_gt_singleton (a b n y p q k : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (T : (2*b).totient=(2*a).totient+12) (S : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q)
    (K : 3 ≤ k) (P11 : 11 ≤ p) (Q7 : 7 ≤ q) (L : p^3 ≤ q^(k+2))
    (B : n=p*q^(k+1)) (F : Squarefree y) (NY : (n=a ∧ y=b) ∨ (n=b ∧ y=a)) : p < y.minFac := by
  let w : ℕ := q^k
  let x : ℕ := q^(k+1)
  have P0 : (0:ℤ) < p := by exact_mod_cast P.pos
  have P7 : (7:ℤ) ≤ p := by omega
  have QZ : (7:ℤ) ≤ q := by exact_mod_cast Q7
  have w343 : 343 ≤ w := (Nat.pow_le_pow_left Q7 3).trans (Nat.pow_le_pow_right Q.pos K)
  have W : (343:ℤ) ≤ w := by exact_mod_cast w343
  have X : (x:ℤ)=(w:ℤ)*q := by simp [x,w,pow_succ]
  have AZ : (n:ℤ)=(p:ℤ)*x := by exact_mod_cast B
  have C : p.Coprime x := ((Nat.coprime_primes P Q).mpr PQ).pow_right _
  have qx : productDefect x=(w:ℤ) := product_defect_prime_power q k Q
  have qp : productDefect p=1 := by simpa using product_defect_prime_power p 0 P
  have qA : productDefect n=(w:ℤ)*((p:ℤ)^2-1)+(x:ℤ)^2 := by
    rw [B,product_defect_mul_coprime p x C,qx,qp]
    ring
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  have Qcap : productDefect y < productDefect n+7*(n:ℤ) := by
    rcases NY with ⟨Hn,Hy⟩|⟨Hn,Hy⟩
    · rw [Hn,Hy]
      have a1 : 1 < a := by have := Nat.totient_le b; omega
      have drop := twice_odd_exact_product_defect_drop a b a1 DN DT DS
      have H : (0:ℤ) ≤ a := by positivity
      omega
    · rw [Hn,Hy]
      have B0 : b=p*q^(k+1) := Hn ▸ B
      have B' : b=q^(k+1)*p^1 := by rw [B0,pow_one,mul_comm]
      have drop := twice_odd_upper_two_powers_defect_gap a b q p (k+1) 1 ha hb N T S Q P PQ.symm Q7 P11 (by omega) (by decide) B'
      omega
  have X4 : (q:ℤ)^4 ≤ x := by
    exact_mod_cast Nat.pow_le_pow_right Q.pos (show 4 ≤ k+1 by omega)
  have X343 : (343:ℤ) ≤ x := by
    have H := mul_le_mul_of_nonneg_left QZ (show 0 ≤ (w:ℤ) by omega)
    rw [X]
    nlinarith only [H,W]
  have X0 : (0:ℤ) < x := by omega
  have Ylo : (n:ℤ)-6 ≤ y := by
    have H : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast DN
    rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have Hx : (p:ℤ)^3 ≤ (q:ℤ)*x := by
    have H : p^3 ≤ q*x := by simpa [x,pow_succ'] using L
    exact_mod_cast H
  have pq : (w:ℤ)*(p:ℤ)^3 ≤ (x:ℤ)^2 := by
    have H := mul_le_mul_of_nonneg_left Hx (show 0 ≤ (w:ℤ) by omega)
    have D := congrArg (fun z : ℤ => z*x) X
    nlinarith only [H,D]
  have seven : 7*(p:ℤ)^2 ≤ 2*(x:ℤ) := by
    have S := pow_le_pow_left₀ (show 0 ≤ (p:ℤ)^3 by positivity) Hx 2
    rw [mul_pow] at S
    have Q2 : (49:ℤ) ≤ (q:ℤ)^2 := by
      have H := pow_le_pow_left₀ (show 0 ≤ (7:ℤ) by decide) QZ 2
      norm_num at H
      exact H
    have N0 := mul_le_mul_of_nonneg_right Q2 (sq_nonneg (q:ℤ))
    have Z : 343*(q:ℤ)^2 ≤ 8*(x:ℤ) := by nlinarith only [N0,X4,sq_nonneg (q:ℤ)]
    have V := mul_le_mul_of_nonneg_right Z (sq_nonneg (x:ℤ))
    have U := mul_le_mul_of_nonneg_left S (show 0 ≤ (343:ℤ) by decide)
    by_contra! h
    have J := pow_lt_pow_left₀ h (show 0 ≤ 2*(x:ℤ) by positivity) (show (3:ℕ) ≠ 0 by decide)
    nlinarith only [V,U,J]
  have qBound : (p:ℤ)*productDefect y < ((p:ℤ)+3)*(x:ℤ)^2 := by
    have H := mul_lt_mul_of_pos_left Qcap P0
    have J := mul_le_mul_of_nonneg_right seven X0.le
    have M := congrArg (fun z : ℤ => 7*(p:ℤ)*z) AZ
    have QF := congrArg (fun z : ℤ => (p:ℤ)*z) qA
    have N0 := mul_nonneg P0.le (show 0 ≤ (w:ℤ) by omega)
    nlinarith only [H,J,M,QF,pq,N0]
  have Y1 : y ≠ 1 := by
    have H := mul_le_mul_of_nonneg_right P7 X0.le
    nlinarith only [Ylo,AZ,H,X343]
  let r := y.minFac
  have R := Nat.minFac_prime Y1
  have Rm : r∈y.primeFactors := Nat.mem_primeFactors.mpr ⟨R,Nat.minFac_dvd y,F.ne_zero⟩
  have rOdd : r%2=1 := by
    have yo : y%2=1 := by rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    by_contra! h
    have H : 2∣r := Nat.dvd_of_mod_eq_zero (by omega)
    have G := Nat.mod_eq_zero_of_dvd (H.trans (Nat.minFac_dvd y))
    omega
  have pOdd : p%2=1 := by
    have no : n%2=1 := by rcases NY with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    rw [B,Nat.mul_mod] at no
    by_contra! h
    have h0 : p%2=0 := by omega
    simp [h0] at no
  have rne : r ≠ p := by
    have C := twice_odd_cores_coprime a b ha hb N T S
    have Pr : p∣n := by rw [B]; exact dvd_mul_right p _
    intro h
    have Py : p∣y := h ▸ Nat.minFac_dvd y
    have D : p∣Nat.gcd a b := by
      apply Nat.dvd_gcd
      · rcases NY with ⟨Hn,Hy⟩|⟨Hn,Hy⟩; exact Hn ▸ Pr; exact Hy ▸ Py
      · rcases NY with ⟨Hn,Hy⟩|⟨Hn,Hy⟩; exact Hy ▸ Py; exact Hn ▸ Pr
    rw [C.gcd_eq_one] at D
    exact P.ne_one (Nat.dvd_one.mp D)
  by_contra! h
  have RP : (r:ℤ) ≤ (p:ℤ)-2 := by omega
  have r0 : (0:ℤ) < r := by exact_mod_cast R.pos
  have Yp : (p:ℤ)*x-6 ≤ y := by omega
  have Yp0 : 0 ≤ (p:ℤ)*x-6 := by
    have H := mul_le_mul_of_nonneg_right P7 X0.le
    nlinarith only [H,X343]
  have D1 := squarefree_prime_product_defect_lower y r F Rm
  have D2 := pow_le_pow_left₀ Yp0 Yp 2
  have D3 := pow_le_pow_left₀ r0.le RP 2
  have D4 := mul_le_mul_of_nonneg_left (D2.trans D1) P0.le
  have D5 := mul_lt_mul_of_pos_left qBound (sq_pos_of_pos r0)
  have D6 := mul_le_mul_of_nonneg_right D3
    (show 0 ≤ ((p:ℤ)+3)*(x:ℤ)^2 by positivity)
  have J1 := mul_nonneg (show 0 ≤ 8*(p:ℤ)-12 by omega) (sq_nonneg (x:ℤ))
  have J2 := mul_pos
    (show 0 < (x:ℤ)-12 by omega) (show 0 < (p:ℤ)^2*x by positivity)
  nlinarith only [D4,D5,D6,J1,J2,P0]


-- GlobalDeficitTwiceOddSquarefreeFourOrientation
private theorem residue_three_even_four (q j : ℕ) (Q4 : q%4=3) : q^(2*j)%4=1 := by
  have E : q^2%4=1 := by rw [Nat.pow_mod,Q4]
  rw [pow_mul,Nat.pow_mod,E,one_pow]
  decide

private theorem residue_three_odd_four (q j : ℕ) (Q4 : q%4=3) : q^(2*j+1)%4=3 := by
  rw [pow_succ,Nat.mul_mod,residue_three_even_four q j Q4,Q4]

private theorem sigma_even_geometric_residue_four (q j : ℕ) (Q4 : q%4=3) :
    (∑ i ∈ Finset.range (2*j+1), q^i)%4=1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
        Nat.add_mod, Nat.add_mod (∑ i ∈ Finset.range (2*j+1), q^i),
        ih, residue_three_odd_four q j Q4]
    rw [show 2*j+1+1=2*(j+1) by omega,residue_three_even_four q (j+1) Q4]

theorem twice_odd_even_power_large_squarefree_orientation (a b n y p q j : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q)
    (B : n=p*q^(2*(j+1))) (F : Squarefree y)
    (NY : (n=a ∧ y=b) ∨ (n=b ∧ y=a)) (Card : 4 ≤ y.primeFactors.card) :
    ((n=a ∧ y=b) ∧ p%48=43 ∧ q%8=7) ∨
    ((n=b ∧ y=a) ∧ p%48=19 ∧ q%8=3) := by
  have YO : y%2=1 := by omega
  have NO : n%2=1 := by omega
  obtain ⟨A3,B3,_,_⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N HT HS
  have N3 : n%3=1 := by omega
  obtain ⟨_,_,NT8,_,N4,_⟩ := twice_odd_squarefree_partner_shape a b n y ha hb N HT HS NY F
  have Q2 : q%2=1 := by
    by_contra! h
    have H : q%2=0 := by omega
    rw [B,Nat.mul_mod,Nat.pow_mod,H] at NO
    simp at NO
  have Q3nz : q%3 ≠ 0 := by
    intro h
    rw [B,Nat.mul_mod,Nat.pow_mod,h] at N3
    simp at N3
  have Q3sq : q^2%3=1 := by
    rw [Nat.pow_mod]
    have h : q%3=1 ∨ q%3=2 := by omega
    rcases h with h|h <;> rw [h]
  have Q3e : q^(2*(j+1))%3=1 := by rw [pow_mul,Nat.pow_mod,Q3sq,one_pow]; decide
  have P3 : p%3=1 := by
    rw [B,Nat.mul_mod,Q3e] at N3
    simpa using N3
  have Q4sq : q^2%4=1 := by
    rw [Nat.pow_mod]
    have h : q%4=1 ∨ q%4=3 := by omega
    rcases h with h|h <;> rw [h]
  have Q4e : q^(2*(j+1))%4=1 := by rw [pow_mul,Nat.pow_mod,Q4sq,one_pow]; decide
  have P4 : p%4=3 := by
    rw [B,Nat.mul_mod,Q4e] at N4
    simpa using N4
  let k := 2*j+1
  have BK : n=p*q^(k+1) := by rw [B,show k+1=2*(j+1) by omega]
  have C : p.Coprime (q^(k+1)) := ((Nat.coprime_primes P Q).mpr PQ).pow_right (k+1)
  have PE : n.totient=(p-1)*(q-1)*q^k := by
    rw [BK,Nat.totient_mul C,Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    ring
  have Q4 : q%4=3 := by
    by_contra! h
    have h1 : q%4=1 := by omega
    obtain ⟨u,HU⟩ := Nat.dvd_of_mod_eq_zero (show (p-1)%2=0 by omega)
    obtain ⟨v,HV⟩ := Nat.dvd_of_mod_eq_zero (show (q-1)%4=0 by omega)
    have D : 8∣n.totient := ⟨u*v*q^k,by rw [PE,HU,HV]; ring⟩
    have := Nat.mod_eq_zero_of_dvd D
    omega
  have QK : q^k%4=3 := residue_three_odd_four q j Q4
  have SG : sg n=(p+1)*sg (q^(2*(j+1))) := by
    rw [B]
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _)]
    have sp : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [sp]
  have SJ : sg (q^(2*(j+1)))%4=1 := by
    unfold sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Q]
    exact sigma_even_geometric_residue_four q (j+1) Q4
  have SMod : sg n%16=(p+1)%16 := by
    let u := (p+1)/4
    let v := sg (q^(2*(j+1)))/4
    have U : p+1=4*u := by omega
    have V : sg (q^(2*(j+1)))=4*v+1 := by omega
    have EQ : sg n=(p+1)+16*(u*v) := by
      rw [SG,V]
      rw [U]
      ring
    rw [EQ]
    omega
  have CalcPhi (PM : p%16=11 ∨ p%16=3) : n.totient%16=4*((3*((q-1)/2%4))%4) := by
    let u := (p-1)/2
    let v := (q-1)/2
    have U : p-1=2*u := by omega
    have V : q-1=2*v := by omega
    have UU : u%4=1 := by rcases PM with h|h <;> omega
    have PH : n.totient=4*(u*v*q^k) := by rw [PE,U,V]; ring
    have Rem : (u*v*q^k)%4=(3*(v%4))%4 := by
      rw [Nat.mul_mod (u*v) (q^k),Nat.mul_mod u v,UU,QK,one_mul,Nat.mod_mod]
      rw [mul_comm]
    have L : (4*(u*v*q^k))%16=4*((u*v*q^k)%4) := by omega
    rw [PH,L,Rem]
  obtain ⟨YD1,YD2⟩ := squarefree_odd_both_pow_two_dvd y F YO
  have Power : 16∣2^y.primeFactors.card := pow_dvd_pow 2 Card
  have YT := Nat.mod_eq_zero_of_dvd (Power.trans YD1)
  have YS := Nat.mod_eq_zero_of_dvd (Power.trans YD2)
  obtain ⟨_,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  rcases NY with O|O
  · have SM : p%16=11 := by rw [O.1] at SMod; rw [O.2] at YS; omega
    have TM := CalcPhi (Or.inl SM)
    rw [O.1] at TM
    rw [O.2] at YT
    have QR : q%8=7 := by omega
    exact Or.inl ⟨O,by omega,QR⟩
  · have SM : p%16=3 := by rw [O.1] at SMod; rw [O.2] at YS; omega
    have TM := CalcPhi (Or.inr SM)
    rw [O.1] at TM
    rw [O.2] at YT
    have QR : q%8=3 := by omega
    exact Or.inr ⟨O,by omega,QR⟩


-- GlobalDeficitTwiceOddSquarefreeTernary
theorem two_base_totient_nine (p q i j : ℕ) (P : p.Prime) (Q : q.Prime)
    (PQ : p ≠ q) (I : 0 < i) (J : 0 < j)
    (P3 : p%3=1) (H : p%9=1 ∨ q%3=1) : 9∣(p^i*q^j).totient := by
  have C := (((Nat.coprime_primes P Q).mpr PQ).pow_left i).pow_right j
  rw [Nat.totient_mul C,Nat.totient_prime_pow P I,Nat.totient_prime_pow Q J]
  have DP : 3∣p-1 := Nat.dvd_of_mod_eq_zero (by have := P.pos; omega)
  rcases H with H|H
  · have D : 9∣p-1 := Nat.dvd_of_mod_eq_zero (by have := P.pos; omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right D _) _
  · have DQ : 3∣q-1 := Nat.dvd_of_mod_eq_zero (by have := Q.pos; omega)
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right DP _) (dvd_mul_of_dvd_right DQ _)


-- GlobalDeficitTwiceOddReverseSixCount
private def geom9 (q k : ℕ) := ∑ i ∈ Finset.range k, q^i

private theorem geom9_congr {q w : ℕ} (H : q ≡ w [MOD 9]) (k : ℕ) :
    geom9 q k ≡ geom9 w k [MOD 9] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold geom9 at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (H.pow k)

private theorem base_six_table :
    ∀ q : Fin 9, q.val%3=2 → q.val^6%9=1 ∧ geom9 q.val 6%9=0 := by
  decide +kernel

private theorem base_six_period (q : ℕ) (Q3 : q%3=2) :
    q^6 ≡ 1 [MOD 9] ∧ geom9 q 6 ≡ 0 [MOD 9] := by
  let r : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  have H : q ≡ r.val [MOD 9] := (Nat.mod_modEq _ _).symm
  have H3 := H.of_dvd (by decide : 3∣9)
  change q%3=r.val%3 at H3
  obtain ⟨E,G⟩ := base_six_table r (H3.symm.trans Q3)
  exact ⟨(H.pow 6).trans (show r.val^6 ≡ 1 [MOD 9] from E),
    (geom9_congr H 6).trans (show geom9 r.val 6 ≡ 0 [MOD 9] from G)⟩

private theorem pow9_period (q k : ℕ) (Q3 : q%3=2) :
    q^k ≡ q^(k%6) [MOD 9] := by
  have B := (base_six_period q Q3).1.pow (k/6)
  rw [one_pow] at B
  have E : q^k=q^(k%6)*(q^6)^(k/6) := by
    conv_lhs => rw [←Nat.mod_add_div k 6]
    rw [pow_add,pow_mul]
  rw [E]
  simpa only [mul_one] using B.mul_left (q^(k%6))

private theorem geom9_add (q u v : ℕ) :
    geom9 q (u+v)=geom9 q u+q^u*geom9 q v := by
  unfold geom9
  rw [Finset.sum_range_add,Finset.mul_sum]
  simp only [pow_add]

private theorem geom9_full_blocks (q m : ℕ) (Q3 : q%3=2) : geom9 q (6*m) ≡ 0 [MOD 9] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 6*(m+1)=6*m+6 by omega,geom9_add]
    have H := (base_six_period q Q3).2.mul_left (q^(6*m))
    have U := ih.add H
    simpa only [mul_zero,add_zero] using U

private theorem geom9_period (q k : ℕ) (Q3 : q%3=2) :
    geom9 q (k+1) ≡ geom9 q (k%6+1) [MOD 9] := by
  have E : k+1=6*(k/6)+(k%6+1) := by omega
  have P := (base_six_period q Q3).1.pow (k/6)
  rw [←pow_mul,one_pow] at P
  conv_lhs => rw [E,geom9_add]
  have L := (geom9_full_blocks q (k/6) Q3).add (P.mul_right (geom9 q (k%6+1)))
  simpa only [one_mul,zero_add] using L

private theorem geom3_congr {q w : ℕ} (H : q ≡ w [MOD 3]) (k : ℕ) :
    geom9 q k ≡ geom9 w k [MOD 3] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold geom9 at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (H.pow k)

private theorem local_pair_linear_mod9 (z r : ℕ) (Z : z%3=1) (R : r%3=1) :
    (z+1)*(r+1) ≡ 2*(z*r+1) [MOD 9] := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, z=3*i+1 := ⟨z/3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, r=3*j+1 := ⟨r/3,by omega⟩
  have E : 2*((3*i+1)*(3*j+1)+1) =
      ((3*i+1)+1)*((3*j+1)+1)+9*(i*j) := by ring
  change _%9=_ %9
  rw [E]
  omega

private theorem finite_sigma_linear_mod9 (s : Finset ℕ) (H : ∀ r∈s, r%3=1) :
    (∏ r ∈ s, r)%3=1 ∧
      2*(∏ r ∈ s, (r+1)) ≡ 2^s.card*((∏ r ∈ s, r)+1) [MOD 9] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert r s R ih =>
    obtain ⟨Z,G⟩ := ih (fun u U => H u (Finset.mem_insert_of_mem U))
    have R3 := H r (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert R,Finset.prod_insert R,Finset.card_insert_of_notMem R]
    constructor
    · rw [Nat.mul_mod,R3,Z]
    · have E := (local_pair_linear_mod9 (∏ u ∈ s, u) r Z R3).mul_left (2^s.card)
      have V := G.mul_right (r+1)
      calc
        2*((r+1)*(∏ u ∈ s, (u+1))) = (2*(∏ u ∈ s, (u+1)))*(r+1) := by ring
        _ ≡ (2^s.card*((∏ u ∈ s, u)+1))*(r+1) [MOD 9] := V
        _ = 2^s.card*(((∏ u ∈ s, u)+1)*(r+1)) := by ring
        _ ≡ 2^s.card*(2*((∏ u ∈ s, u)*r+1)) [MOD 9] := E
        _ = 2^(s.card+1)*(r*(∏ u ∈ s, u)+1) := by rw [pow_succ]; ring

private theorem sigma_factored_squarefree (n : ℕ) (F : Squarefree n) :
    sg n=∏ r ∈ n.primeFactors, (r+1) := by
  unfold sg
  rw [←ArithmeticFunction.isMultiplicative_sigma.prod_primeFactors F]
  apply Finset.prod_congr rfl
  intro r R
  have P := Nat.prime_of_mem_primeFactors R
  simpa [pow_one,Finset.sum_range_succ,Nat.add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)

private theorem squarefree_nonzero_sigma_factor_one (n : ℕ) (F : Squarefree n)
    (N : n%3=1) (S : sg n%3 ≠ 0) : ∀ r∈n.primeFactors, r%3=1 := by
  intro r R
  have D := Nat.dvd_of_mem_primeFactors R
  have R0 : r%3 ≠ 0 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans D)
    omega
  have R2 : r%3 ≠ 2 := by
    intro h
    have U : (r+1)∣sg n := by
      rw [sigma_factored_squarefree n F]
      exact Finset.dvd_prod_of_mem _ R
    have V : 3∣r+1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact S (Nat.mod_eq_zero_of_dvd (V.trans U))
  omega

private theorem residue_p_from_phi (p z : ℕ) (P : 1 ≤ p) (H : p%3=1) (Z : z%3=2)
    (F : ((p-1)*z)%9=3) : p%9=7 := by
  rw [Nat.mul_mod] at F
  have A : (p-1)%9=0 ∨ (p-1)%9=3 ∨ (p-1)%9=6 := by omega
  have B : z%9=2 ∨ z%9=5 ∨ z%9=8 := by omega
  rcases A with A|A|A <;> rcases B with B|B|B <;> rw [A,B] at F <;> norm_num at F <;> omega

private theorem two_pow_mod_nine_unique :
    ∀ r : Fin 6, 4=(2:ℕ)^r.val%9 → r.val=2 := by decide +kernel

theorem twice_odd_reverse_six_multiple_squarefree_count (a b p q m : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (M0 : 0< m)
    (B : b=p*q^(6*m)) (F : Squarefree a) :
    p%9=7 ∧ q%3=2 ∧ a.primeFactors.card%6=2 ∧ 8 ≤ a.primeFactors.card := by
  obtain ⟨A3,B3,_,_⟩ := twice_odd_cores_one_mod_three_and_phi_zero a b ha hb N HT HS
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  have HCard := (twice_odd_squarefree_partner_shape a b b a ha hb N HT HS (Or.inr ⟨rfl,rfl⟩) F).1
  have Qnz : q%3 ≠ 0 := by
    intro h
    have B' := B3
    rw [B,Nat.mul_mod,Nat.pow_mod,h,zero_pow (by omega : 6*m ≠ 0)] at B'
    simp at B'
  have Qeither : q%3=1 ∨ q%3=2 := by omega
  have QSQ : q^2%3=1 := by
    rw [Nat.pow_mod]
    rcases Qeither with h|h <;> rw [h]
  have Q6 : q^(6*m)%3=1 := by
    rw [show 6*m=2*(3*m) by ring,pow_mul,Nat.pow_mod,QSQ,one_pow]
    decide
  have P3 : p%3=1 := by
    have B' := B3
    rw [B,Nat.mul_mod,Q6] at B'
    simpa using B'
  have SG : sg b=(p+1)*geom9 q (6*m+1) := by
    rw [B]
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _)]
    have sp : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [sp,ArithmeticFunction.sigma_one_apply_prime_pow Q]
    rfl
  have G3 : geom9 q (6*m+1)%3=1 := by
    rcases Qeither with h|h
    · have H : q ≡ 1 [MOD 3] := h
      have U := geom3_congr H (6*m+1)
      have V : geom9 1 (6*m+1)=6*m+1 := by simp [geom9]
      rw [V] at U
      change geom9 q (6*m+1)%3=(6*m+1)%3 at U
      exact U.trans (show (6*m+1)%3=1 by omega)
    · have H := (geom9_period q (6*m) h).of_dvd (by decide : 3∣9)
      rw [show (6*m)%6+1=1 by omega] at H
      exact H.trans (show geom9 q 1 ≡ 1 [MOD 3] by simp [geom9,Nat.ModEq])
  have SB3 : sg b%3=2 := by
    rw [SG,Nat.mul_mod,G3,mul_one,Nat.mod_mod]
    omega
  have SA3 : sg a%3 ≠ 0 := by omega
  have All := squarefree_nonzero_sigma_factor_one a F A3 SA3
  have TD : 3^a.primeFactors.card∣a.totient := by
    rw [Nat.totient_eq_prod_factorization F.ne_zero,Nat.prod_factorization_eq_prod_primeFactors,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r R
    have H := All r R
    have := (Nat.prime_of_mem_primeFactors R).pos
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (r-1)%3=0)) _
  have TA9 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 3 (show 2 ≤ a.primeFactors.card by omega)).trans TD)
  have TB9 : b.totient%9=3 := by omega
  have Q3 : q%3=2 := by
    by_contra! h
    have D := two_base_totient_nine p q 1 (6*m) P Q PQ (by omega) (by omega) P3 (Or.inr (by omega))
    rw [pow_one,←B] at D
    have := Nat.mod_eq_zero_of_dvd D
    omega
  let k := 6*m-1
  have KB : k+1=6*m := by dsimp [k]; omega
  have PE : b.totient=(p-1)*((q-1)*q^k) := by
    have B' : b=p*q^(k+1) := by rw [KB]; exact B
    rw [B',Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
        Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    ring
  have KO : k=2*(3*m-1)+1 := by dsimp [k]; omega
  have QK : q^k%3=2 := by
    rw [KO,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (q^2),QSQ,one_pow,Q3]
    decide
  have Z3 : ((q-1)*q^k)%3=2 := by
    rw [Nat.mul_mod,QK,show (q-1)%3=1 by omega]
  have PR : p%9=7 := residue_p_from_phi p _ P.one_lt.le P3 Z3 (PE ▸ TB9)
  have Q9 : q^(6*m)%9=1 := by
    have H := pow9_period q (6*m) Q3
    rw [show (6*m)%6=0 by omega,pow_zero] at H
    exact H
  have G9 : geom9 q (6*m+1)%9=1 := by
    have H := geom9_period q (6*m) Q3
    rw [show (6*m)%6+1=1 by omega] at H
    exact H.trans (show geom9 q 1 ≡ 1 [MOD 9] by simp [geom9,Nat.ModEq])
  have B9 : b%9=7 := by rw [B,Nat.mul_mod,Q9,PR]
  have SB9 : sg b%9=8 := by rw [SG,Nat.mul_mod,G9,mul_one,Nat.mod_mod]; omega
  have A9 : a%9=1 := by omega
  have SA9 : sg a%9=4 := by omega
  obtain ⟨_,L⟩ := finite_sigma_linear_mod9 a.primeFactors All
  rw [Nat.prod_primeFactors_of_squarefree F,←sigma_factored_squarefree a F] at L
  change (2*sg a)%9=(2^a.primeFactors.card*(a+1))%9 at L
  rw [Nat.mul_mod 2 (sg a), SA9, Nat.mul_mod (2^a.primeFactors.card),
      show (a+1)%9=2 by omega] at L
  have Two : (2:ℕ)^a.primeFactors.card%9=4 := by
    have H := Nat.mod_lt (2^a.primeFactors.card) (show 0 < 9 by decide)
    omega
  have Period := pow9_period 2 a.primeFactors.card (by decide)
  change (2:ℕ)^a.primeFactors.card%9=2^(a.primeFactors.card%6)%9 at Period
  rw [Two] at Period
  have H : a.primeFactors.card%6 < 6 := Nat.mod_lt _ (by decide)
  have AC : a.primeFactors.card%6=2 :=
    two_pow_mod_nine_unique ⟨_,H⟩ Period
  exact ⟨PR,Q3,AC,by omega⟩


-- GlobalDeficitTwiceOddReverseSixthGrowth
theorem twice_odd_reverse_sixth_growth_bound (a b p q : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (P7 : 7 ≤ p) (Q7 : 7 ≤ q)
    (B : b=p*q^6) (F : Squarefree a) :
    p < q ∧ 2187*p^3 ≤ 4*q^2 := by
  let x : ℤ := p
  let y : ℤ := q
  let m := max x y
  have X : 7 ≤ x := by dsimp [x]; exact_mod_cast P7
  have Y : 7 ≤ y := by dsimp [y]; exact_mod_cast Q7
  have X0 : 0 < x := by omega
  have Y0 : 0 < y := by omega
  have MX : x ≤ m := le_max_left _ _
  have MY : y ≤ m := le_max_right _ _
  have M0 : 0< m := X0.trans_le MX
  have BZ : (b:ℤ)=x*y^6 := by dsimp [x,y]; exact_mod_cast B
  obtain ⟨_,_,_,HC⟩ := twice_odd_reverse_six_multiple_squarefree_count a b p q 1
    ha hb N HT HS P Q PQ (by decide) (by simpa using B) F
  have DLB := eight_distinct_squarefree_defect_growth a F HC
  have Jump := twice_odd_core_defect_jump a b ha hb N HT HS
  obtain ⟨DN,_,_⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  have DNZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast DN
  have SB : (sg b:ℤ)=(x+1)*(y^6+y^5+y^4+y^3+y^2+y+1) := by
    rw [B]
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
        ArithmeticFunction.sigma_one_apply_prime_pow (i:=6) Q]
    have SP : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [SP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    dsimp [x,y]
    ring
  have PB : (b.totient:ℤ)=(x-1)*(y-1)*y^5 := by
    rw [B,Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
      Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    push_cast [Nat.cast_sub P.one_lt.le,Nat.cast_sub Q.one_lt.le]
    dsimp [x,y]
    ring
  have DB : defect b=2*y^5+(x+1)*(y^4+y^3+y^2+y+1) := by
    unfold defect
    rw [SB,PB,BZ]
    ring
  let J := y^4+y^3+y^2+y+1
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have Tail : 2*J ≤ 3*y^4 := by
    have V : (y-1)*J=y^5-1 := by dsimp [J]; ring
    have W := mul_nonneg (show 0 ≤ y-3 by omega) (pow_nonneg Y0.le 4)
    have H : 0 ≤ (y-1)*(3*y^4-2*J) := by nlinarith only [V,W,sq_nonneg y]
    by_contra! h
    exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg (by omega) (by omega))
  have A1 := mul_le_mul_of_nonneg_right (show 3*(x+1) ≤ 4*m by omega) J0
  have A2 := mul_le_mul_of_nonneg_left Tail (show 0 ≤ 2*m by omega)
  have A3 := mul_le_mul_of_nonneg_right MY (pow_nonneg Y0.le 4)
  have Upper : defect a ≤ 4*m*y^4 := by
    change defect b=2*y^5+(x+1)*J at DB
    nlinarith only [A1,A2,A3,DB,Jump]
  have AZ : (0:ℤ) ≤ a := by positivity
  have D0 := (small_defect_classification a).1
  have Upper4 := pow_le_pow_left₀ D0 Upper 4
  have Ypow : 7^6 ≤ y^6 := pow_le_pow_left₀ (by decide) Y 6
  have N0 : 0 ≤ x*y^6 := by positivity
  have NB : 24 ≤ x*y^6 := by
    have L := mul_le_mul_of_nonneg_right X (pow_nonneg Y0.le 6)
    norm_num at Ypow
    linarith only [L,Ypow]
  have Low : 3*(x*y^6) ≤ 4*(a:ℤ) := by omega
  have Low3 := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(x*y^6)) Low 3
  have E : y^16*(2187*x^3*y^2) ≤ y^16*(4*m^4) := by
    have L := mul_le_mul_of_nonneg_left Low3 (show (0:ℤ) ≤ 5184 by decide)
    nlinarith only [L,DLB,Upper4]
  have M : 2187*x^3*y^2 ≤ 4*m^4 := le_of_mul_le_mul_left E (pow_pos Y0 _)
  have PL : p^2 < 48*q^3 := by
    by_contra! H
    exact twice_odd_squarefree_even_power_quadratic_singleton_bound a b b a p q 5 3
      ha hb N HT HS P Q PQ (by decide) (by decide) Q7 (by simpa using H) B F (Or.inr ⟨rfl,rfl⟩)
  have XY : x < y := by
    by_contra! W
    rw [show m=x from max_eq_left W] at M
    have MP : 2187*y^2 ≤ 4*x := by
      apply le_of_mul_le_mul_left _ (pow_pos X0 3)
      nlinarith only [M]
    have YY : 7*y^2 ≤ x := by nlinarith only [MP,sq_nonneg y]
    have YY2 := pow_le_pow_left₀ (by positivity : 0 ≤ 7*y^2) YY 2
    have YP := mul_le_mul_of_nonneg_right Y (pow_nonneg Y0.le 3)
    have PLZ : x^2 < 48*y^3 := by dsimp [x,y]; exact_mod_cast PL
    nlinarith only [YY2,YP,PLZ,pow_nonneg Y0.le 3]
  rw [show m=y from max_eq_right XY.le] at M
  have L : 2187*x^3 ≤ 4*y^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos Y0 2)
    nlinarith only [M]
  dsimp [x,y] at XY L
  exact ⟨by exact_mod_cast XY,by exact_mod_cast L⟩


-- GlobalDeficitTwiceOddReverseSixthExactEight
private theorem squarefree_prime_blocks_four_rest (n k : ℕ) (F : Squarefree n)
    (H : 4+k ≤ n.primeFactors.card) :
    ∃ a b : ℕ, n=a*b ∧ a.Coprime b ∧ 4 ≤ a.primeFactors.card ∧ k ≤ b.primeFactors.card := by
  obtain ⟨s,S,C⟩ := Finset.exists_subset_card_eq (show 4 ≤ n.primeFactors.card by omega)
  let t := n.primeFactors \ s
  let a := ∏ p ∈ s,p
  let b := ∏ p ∈ t,p
  have P (p : ℕ) (h : p∈s) : p.Prime := Nat.prime_of_mem_primeFactors (S h)
  have Q (p : ℕ) (h : p∈t) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
  have A : a.primeFactors=s := Nat.primeFactors_prod P
  have B : b.primeFactors=t := Nat.primeFactors_prod Q
  have A0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (P p h).ne_zero)
  have B0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (Q p h).ne_zero)
  have CP : a.Coprime b := by
    rw [←Nat.disjoint_primeFactors A0 B0,A,B]
    exact Finset.disjoint_sdiff
  have G : n=a*b := by
    have H' := Finset.prod_sdiff (f:=fun p : ℕ => p) S
    change b*a=∏ p ∈ n.primeFactors,p at H'
    rw [Nat.prod_primeFactors_of_squarefree F,mul_comm] at H'
    exact H'.symm
  have T : t.card=n.primeFactors.card-s.card := Finset.card_sdiff_of_subset S
  exact ⟨a,b,G,CP,by rw [A,C],by rw [B,T]; omega⟩

private theorem four_card_defect_nonnegative_shift_TwiceOddReverseSixthExactEight (a : ℕ) (H : 4 ≤ a.primeFactors.card) :
    0 ≤ defect a-2 := by
  have A := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega : 0 < a.primeFactors.card))
  obtain ⟨u,v,U,C,P,W⟩ := extract_coprime_prime_power a A
  have V := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega : 0 < v.primeFactors.card))
  have D := (coprime_defect_components u v U V C).2.2
  rw [P]
  omega

private theorem cubic_amgm_int (x y z : ℤ) (X : 0 ≤ x) (Y : 0 ≤ y) (Z : 0 ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  have main (a b c : ℤ) (A : 0 ≤ a) (AB : a ≤ b) (AC : a ≤ c) :
      27*(a*b*c) ≤ (a+b+c)^3 := by
    let d := b-a
    let e := c-a
    have Q : 0 ≤ d^2-d*e+e^2 := by nlinarith only [sq_nonneg d,sq_nonneg e,sq_nonneg (d-e)]
    have V := mul_nonneg (show 0 ≤ 9*a by omega) Q
    have W : 0 ≤ (d+e)^3 := pow_nonneg (by dsimp [d,e]; omega) _
    dsimp [d,e] at V W
    nlinarith only [V,W]
  by_cases XY : x ≤ y
  · by_cases XZ : x ≤ z
    · exact main x y z X XY XZ
    · have h := main z x y Z (by omega) (by omega)
      calc
        27*(x*y*z)=27*(z*x*y) := by ring
        _ ≤ (z+x+y)^3 := h
        _ = (x+y+z)^3 := by ring
  · by_cases YZ : y ≤ z
    · simpa only [add_comm y x,mul_comm y x] using main y x z Y (by omega) YZ
    · have h := main z x y Z (by omega) (by omega)
      calc
        27*(x*y*z)=27*(z*x*y) := by ring
        _ ≤ (z+x+y)^3 := h
        _ = (x+y+z)^3 := by ring

private theorem delta_add_block (a b : ℕ) (C : a.Coprime b) :
    (a:ℤ)*defect b+(b:ℤ)*defect a ≤ defect (a*b) := by
  have E := defect_coprime a b C
  have U := mul_nonneg (upper_nonneg a) (upper_nonneg b)
  have L := mul_nonneg (lower_nonneg a) (lower_nonneg b)
  omega

theorem twelve_distinct_squarefree_defect_growth (n : ℕ) (F : Squarefree n)
    (H : 12 ≤ n.primeFactors.card) : 2176782336*(n:ℤ)^5 ≤ defect n^6 := by
  obtain ⟨a,v,R,C,A,V⟩ := squarefree_prime_blocks_four_rest n 8 F H
  have SV := Squarefree.squarefree_of_dvd (show v∣n by rw [R]; exact dvd_mul_left _ _) F
  obtain ⟨b,c,S,E,B,D⟩ := squarefree_prime_blocks_four_rest v 4 SV V
  subst v
  let da := defect a-2
  let db := defect b-2
  let dc := defect c-2
  let X := (b:ℤ)*(c:ℤ)*da
  let Y := (a:ℤ)*(c:ℤ)*db
  let Z := (a:ℤ)*(b:ℤ)*dc
  have A0 : 0 ≤ da := four_card_defect_nonnegative_shift_TwiceOddReverseSixthExactEight a A
  have B0 : 0 ≤ db := four_card_defect_nonnegative_shift_TwiceOddReverseSixthExactEight b B
  have C0 : 0 ≤ dc := four_card_defect_nonnegative_shift_TwiceOddReverseSixthExactEight c D
  have X0 : 0 ≤ X := by dsimp [X]; positivity
  have Y0 : 0 ≤ Y := by dsimp [Y]; positivity
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have G := delta_add_block a (b*c) C
  have K := mul_le_mul_of_nonneg_left (delta_add_block b c E) (show (0:ℤ) ≤ a by positivity)
  have HH : X+Y+Z ≤ defect n := by
    rw [R]
    push_cast at G
    dsimp [X,Y,Z,da,db,dc]
    have AN : (0:ℤ) ≤ a := by positivity
    have BN : (0:ℤ) ≤ b := by positivity
    have CN : (0:ℤ) ≤ c := by positivity
    nlinarith only [G,K,mul_nonneg AN BN,mul_nonneg BN CN,mul_nonneg AN CN]
  have AM := cubic_amgm_int X Y Z X0 Y0 Z0
  have L1 : 144*(a:ℤ) ≤ da^2 := defect_at_least_four_distinct_primes a A
  have L2 : 144*(b:ℤ) ≤ db^2 := defect_at_least_four_distinct_primes b B
  have L3 : 144*(c:ℤ) ≤ dc^2 := defect_at_least_four_distinct_primes c D
  have L12 := mul_le_mul L1 L2 (show 0 ≤ 144*(b:ℤ) by positivity) (sq_nonneg da)
  have L := mul_le_mul L12 L3 (show 0 ≤ 144*(c:ℤ) by positivity)
    (mul_nonneg (sq_nonneg da) (sq_nonneg db))
  have NZ : (n:ℤ)=(a:ℤ)*b*c := by rw [R]; push_cast; ring
  have AX : 2176782336*(n:ℤ)^5 ≤ (27*(X*Y*Z))^2 := by
    have GG := mul_le_mul_of_nonneg_left L (show 0 ≤ 729*(n:ℤ)^4 by positivity)
    rw [NZ] at GG ⊢
    dsimp [X,Y,Z]
    nlinarith only [GG]
  have A4 := pow_le_pow_left₀ (show 0 ≤ 27*(X*Y*Z) by positivity) AM 2
  have A6 : (27*(X*Y*Z))^2 ≤ (X+Y+Z)^6 := by simpa only [←pow_mul] using A4
  exact AX.trans (A6.trans (pow_le_pow_left₀ (by positivity) HH 6))

theorem twice_odd_reverse_sixth_has_exactly_eight (a b p q : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (P7 : 7 ≤ p) (Q7 : 7 ≤ q)
    (B : b=p*q^6) (F : Squarefree a) :
    a.primeFactors.card=8 := by
  let x : ℤ := p
  let y : ℤ := q
  have PL := (twice_odd_reverse_sixth_growth_bound a b p q ha hb N HT HS P Q PQ P7 Q7 B F).1
  let m := y
  have X : 7 ≤ x := by dsimp [x]; exact_mod_cast P7
  have Y : 7 ≤ y := by dsimp [y]; exact_mod_cast Q7
  have X0 : 0 < x := by omega
  have Y0 : 0 < y := by omega
  have MX : x ≤ m := by dsimp [x,y,m]; exact_mod_cast PL.le
  have MY : y ≤ m := le_rfl
  have M0 : 0< m := X0.trans_le MX
  have BZ : (b:ℤ)=x*y^6 := by dsimp [x,y]; exact_mod_cast B
  obtain ⟨_,_,HCmod,HC⟩ := twice_odd_reverse_six_multiple_squarefree_count a b p q 1
    ha hb N HT HS P Q PQ (by decide) (by simpa using B) F

  have Jump := twice_odd_core_defect_jump a b ha hb N HT HS
  obtain ⟨DN,_,_⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  have DNZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast DN
  have SB : (sg b:ℤ)=(x+1)*(y^6+y^5+y^4+y^3+y^2+y+1) := by
    rw [B]
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
        ArithmeticFunction.sigma_one_apply_prime_pow (i:=6) Q]
    have SP : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [SP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    dsimp [x,y]
    ring
  have PB : (b.totient:ℤ)=(x-1)*(y-1)*y^5 := by
    rw [B,Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
      Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    push_cast [Nat.cast_sub P.one_lt.le,Nat.cast_sub Q.one_lt.le]
    dsimp [x,y]
    ring
  have DB : defect b=2*y^5+(x+1)*(y^4+y^3+y^2+y+1) := by
    unfold defect
    rw [SB,PB,BZ]
    ring
  let J := y^4+y^3+y^2+y+1
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have Tail : 2*J ≤ 3*y^4 := by
    have V : (y-1)*J=y^5-1 := by dsimp [J]; ring
    have W := mul_nonneg (show 0 ≤ y-3 by omega) (pow_nonneg Y0.le 4)
    have H : 0 ≤ (y-1)*(3*y^4-2*J) := by nlinarith only [V,W,sq_nonneg y]
    by_contra! h
    exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg (by omega) (by omega))
  have A1 := mul_le_mul_of_nonneg_right (show 3*(x+1) ≤ 4*m by omega) J0
  have A2 := mul_le_mul_of_nonneg_left Tail (show 0 ≤ 2*m by omega)
  have A3 := mul_le_mul_of_nonneg_right MY (pow_nonneg Y0.le 4)
  have Upper : defect a ≤ 4*m*y^4 := by
    change defect b=2*y^5+(x+1)*J at DB
    nlinarith only [A1,A2,A3,DB,Jump]
  have AZ : (0:ℤ) ≤ a := by positivity
  have D0 := (small_defect_classification a).1
  have Ypow : 7^6 ≤ y^6 := pow_le_pow_left₀ (by decide) Y 6
  have N0 : 0 ≤ x*y^6 := by positivity
  have NB : 24 ≤ x*y^6 := by
    have L := mul_le_mul_of_nonneg_right X (pow_nonneg Y0.le 6)
    norm_num at Ypow
    linarith only [L,Ypow]
  have Low : 3*(x*y^6) ≤ 4*(a:ℤ) := by omega

  by_contra H
  have A12 : 12 ≤ a.primeFactors.card := by omega
  have DBound := twelve_distinct_squarefree_defect_growth a F A12
  have Lower5 := pow_le_pow_left₀ (show 0 ≤ 3*(x*y^6) by positivity) Low 5
  have Upper6 := pow_le_pow_left₀ D0 Upper 6
  change defect a ^ 6 ≤ (4*y*y^4)^6 at Upper6
  have K := mul_le_mul_of_nonneg_left Lower5 (show (0:ℤ) ≤ 2176782336 by decide)
  have J := mul_le_mul_of_nonneg_left DBound (show (0:ℤ) ≤ 1024 by decide)
  have W := mul_le_mul_of_nonneg_left Upper6 (show (0:ℤ) ≤ 1024 by decide)
  have M : 2176782336*243*x^5*y^30 ≤ 4194304*y^30 := by
    nlinarith only [K,J,W]
  have X1 : 1 ≤ x^5 := by
    simpa using pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) (show 1 ≤ x by omega) 5
  have R := mul_le_mul_of_nonneg_right X1 (show 0 ≤ y^30 by positivity)
  have YK : 0 < y^30 := by positivity
  nlinarith only [R,M,YK]


-- GlobalDeficitTwiceOddReverseSixthDyadic
private def sum6 (q : ℕ) := q^6+q^5+q^4+q^3+q^2+q+1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem reverse_sixth_mod256_table :
    ∀ i : Fin 16, ∀ j : Fin 32,
    let p := 16*i.val+3
    let q := 8*j.val+3
    (p+1)*sum6 q%256=4 → (p+255)*(q+255)*q^5%256=12 →
    p=243 ∧ q%128=19 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem twice_odd_reverse_sixth_dyadic (a b p q : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (P7 : 7 ≤ p) (Q7 : 7 ≤ q)
    (B : b=p*q^6) (F : Squarefree a) :
    p%2304=1267 ∧ q%384=275 ∧ 3571 ≤ p ∧ 4989971 ≤ q := by
  have K := twice_odd_reverse_sixth_has_exactly_eight a b p q ha hb N HT HS P Q PQ P7 Q7 B F
  have O := twice_odd_even_power_large_squarefree_orientation a b b a p q 2
    ha hb N HT HS P Q PQ B F (Or.inr ⟨rfl,rfl⟩) (by omega)
  have PP : p%16=3 := by rcases O with A|A <;> omega
  have QQ : q%8=3 := by rcases O with A|A <;> omega
  obtain ⟨P9,Q3,_,_⟩ := twice_odd_reverse_six_multiple_squarefree_count a b p q 1
    ha hb N HT HS P Q PQ (by decide) B F
  obtain ⟨T,S⟩ := squarefree_odd_both_pow_two_dvd a F ha
  rw [K] at T S
  have T0 : a.totient%256=0 := Nat.mod_eq_zero_of_dvd T
  have S0 : sg a%256=0 := Nat.mod_eq_zero_of_dvd S
  obtain ⟨_,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  have T12 : b.totient%256=12 := by omega
  have S4 : sg b%256=4 := by omega
  have TS : b.totient=(p-1)*(q-1)*q^5 := by
    rw [B,Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
      Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    ring
  have SG : sg b=(p+1)*sum6 q := by
    rw [B]
    unfold sg sum6
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
        ArithmeticFunction.sigma_one_apply_prime_pow (i:=6) Q]
    have SP : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [SP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  let i : Fin 16 := ⟨p%256/16,by omega⟩
  let j : Fin 32 := ⟨q%256/8,by omega⟩
  have PI : p%256=16*i.val+3 := by dsimp [i]; omega
  have QI : q%256=8*j.val+3 := by dsimp [j]; omega
  have MP : p ≡ (16*i.val+3) [MOD 256] := PI ▸ (Nat.mod_modEq _ _).symm
  have MQ : q ≡ (8*j.val+3) [MOD 256] := QI ▸ (Nat.mod_modEq _ _).symm
  have A (z r : ℕ) (Z : 1 ≤ z) (R : z ≡ r [MOD 256]) : z-1 ≡ r+255 [MOD 256] := by
    change z%256=r%256 at R
    change (z-1)%256=(r+255)%256
    omega
  have HT' := ((A p _ P.one_lt.le MP).mul (A q _ Q.one_lt.le MQ)).mul (MQ.pow 5)
  rw [←TS] at HT'
  have HS' : sum6 q ≡ sum6 (8*j.val+3) [MOD 256] := by
    unfold sum6
    exact ((((((MQ.pow 6).add (MQ.pow 5)).add (MQ.pow 4)).add (MQ.pow 3)).add (MQ.pow 2)).add MQ).add_right 1
  have SS' := (MP.add_right 1).mul HS'
  rw [←SG] at SS'
  change _%256=_ at HT' SS'
  obtain ⟨V,W⟩ := reverse_sixth_mod256_table i j (SS'.symm.trans S4) (HT'.symm.trans T12)
  have UP : p%2304=1267 := by omega
  have UQ : q%384=275 := by omega
  have LP : 3571 ≤ p := by
    by_contra! R
    have Z : p=1267 := by omega
    exact (by decide : ¬Nat.Prime 1267) (Z ▸ P)
  have Bound := (twice_odd_reverse_sixth_growth_bound a b p q ha hb N HT HS P Q PQ P7 Q7 B F).2
  have X := Nat.mul_le_mul_left 2187 (Nat.pow_le_pow_left LP 3)
  have G : 4989755 ≤ q := by
    by_contra! R
    have L := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show q ≤ 4989754 by omega) 2)
    norm_num at L X
    omega
  exact ⟨UP,UQ,LP,by omega⟩


-- GlobalDeficitTwiceOddReverseSixthClosed
private theorem product_loss_min_bound (s : Finset ℕ) (r : ℤ)
    (R : 0 ≤ r) (A : ∀ t∈s, r ≤ (t:ℤ)) (B : ∀ t∈s, 1 ≤ (t:ℤ)) :
    r*((∏ t∈s,(t:ℤ))-(∏ t∈s,((t:ℤ)-1))) ≤ (s.card:ℤ)*(∏ t∈s,(t:ℤ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ps ih =>
    have AP := A p (Finset.mem_insert_self _ _)
    have BP := B p (Finset.mem_insert_self _ _)
    have BS (t : ℕ) (T : t∈s) := B t (Finset.mem_insert_of_mem T)
    have IH := ih (fun t T => A t (Finset.mem_insert_of_mem T)) BS
    let x := ∏ t∈s,(t:ℤ)
    let y := ∏ t∈s,((t:ℤ)-1)
    have X : 0 ≤ x := Finset.prod_nonneg (fun t T => by positivity)
    have Y : 0 ≤ y := Finset.prod_nonneg (fun t T => by have := BS t T; omega)
    have YX : y ≤ x := by
      apply Finset.prod_le_prod
      · intro t T
        have := BS t T
        omega
      · intro t T
        omega
    have H := mul_le_mul YX AP R X
    have J := mul_le_mul_of_nonneg_left IH (show 0 ≤ (p:ℤ) by positivity)
    rw [Finset.prod_insert ps,Finset.prod_insert ps,Finset.card_insert_of_notMem ps]
    push_cast
    change r*((p:ℤ)*x-((p:ℤ)-1)*y) ≤ ((s.card:ℤ)+1)*((p:ℤ)*x)
    nlinarith only [H,J]

private theorem squarefree_phi_int_product (n : ℕ) (F : Squarefree n) :
    (n.totient:ℤ)=∏ t∈n.primeFactors,((t:ℤ)-1) := by
  rw [Nat.totient_eq_prod_factorization F.ne_zero,Nat.prod_factorization_eq_prod_primeFactors]
  push_cast
  apply Finset.prod_congr rfl
  intro t T
  have P := Nat.prime_of_mem_primeFactors T
  have A := (Nat.squarefree_iff_factorization_le_one F.ne_zero).mp F t
  have B : t ∈ n.factorization.support := by simpa using T
  have C := Finsupp.mem_support_iff.mp B
  rw [show n.factorization t=1 by omega]
  simp [Nat.cast_sub P.one_lt.le]

theorem twice_odd_reverse_sixth_no_squarefree (a b p q : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12) (HT : (2*b).totient=(2*a).totient+12) (HS : sg (2*b)=sg (2*a)+12)
    (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q) (P7 : 7 ≤ p) (Q7 : 7 ≤ q)
    (B : b=p*q^6) (F : Squarefree a) : False := by
  obtain ⟨_,_,Pmin,Qmin⟩ := twice_odd_reverse_sixth_dyadic a b p q ha hb N HT HS P Q PQ P7 Q7 B F
  obtain ⟨PQlt,G⟩ := twice_odd_reverse_sixth_growth_bound a b p q ha hb N HT HS P Q PQ P7 Q7 B F
  have HC := twice_odd_reverse_sixth_has_exactly_eight a b p q ha hb N HT HS P Q PQ P7 Q7 B F
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N HT HS
  let x : ℤ := p
  let y : ℤ := q
  let r := a.minFac
  have X : 3571 ≤ x := by dsimp [x]; exact_mod_cast Pmin
  have Y : 4989971 ≤ y := by dsimp [y]; exact_mod_cast Qmin
  have X0 : 0 < x := by omega
  have Y0 : 0 < y := by omega
  have R0 : (0:ℤ) < r := by exact_mod_cast Nat.minFac_pos a
  have BZ : (b:ℤ)=x*y^6 := by dsimp [x,y]; exact_mod_cast B
  have DNZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast DN
  have DTZ : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast DT
  have GS : 2187*x^3 ≤ 4*y^2 := by dsimp [x,y]; exact_mod_cast G
  have Ratio : 1000*x ≤ y := by
    have W := mul_le_mul_of_nonneg_right (show (4:ℤ)*1000^2 ≤ 2187*x by omega) (sq_nonneg x)
    have V : (1000*x)^2 ≤ y^2 := by nlinarith only [W,GS]
    exact le_of_pow_le_pow_left₀ (by decide) Y0.le V
  have A1 : a ≠ 1 := by rintro rfl; simp at HC
  have RM : r∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime A1,Nat.minFac_dvd a,F.ne_zero⟩
  have MinP : p < r := by
    have Pow : p^3 ≤ q^7 := (pow_le_pow_left' PQlt.le 3).trans (Nat.pow_le_pow_right Q.pos (by decide))
    exact twice_odd_squarefree_partner_min_prime_gt_singleton a b b a p q 5
      ha hb N HT HS P Q PQ (by decide) (by omega) Q7 Pow B F (Or.inr ⟨rfl,rfl⟩)
  have AN : (∏ t∈a.primeFactors,(t:ℤ))=(a:ℤ) := by
    have H := congrArg (fun z : ℕ => (z:ℤ)) (Nat.prod_primeFactors_of_squarefree F)
    push_cast at H
    exact H
  have Loss := product_loss_min_bound a.primeFactors r R0.le
    (fun t T => by exact_mod_cast Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors T).two_le (Nat.dvd_of_mem_primeFactors T))
    (fun t T => by exact_mod_cast (Nat.prime_of_mem_primeFactors T).one_lt.le)
  rw [AN,←squarefree_phi_int_product a F,HC] at Loss
  norm_num at Loss
  have PB : (b.totient:ℤ)=(x-1)*(y-1)*y^5 := by
    rw [B,Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
      Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    push_cast [Nat.cast_sub P.one_lt.le,Nat.cast_sub Q.one_lt.le]
    dsimp [x,y]
    ring
  have LL : y^6 ≤ (a:ℤ)-(a.totient:ℤ) := by
    have W := mul_nonneg (show 0 ≤ x-1 by omega) (pow_nonneg Y0.le 5)
    nlinarith only [PB,DTZ,BZ,DNZ,W]
  have R8 : (r:ℤ) ≤ 8*x := by
    apply le_of_mul_le_mul_right _ (pow_pos Y0 6)
    have W := mul_le_mul_of_nonneg_left LL R0.le
    nlinarith only [Loss,W,BZ,DNZ]
  have SB : (sg b:ℤ)=(x+1)*(y^6+y^5+y^4+y^3+y^2+y+1) := by
    rw [B]
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
        ArithmeticFunction.sigma_one_apply_prime_pow (i:=6) Q]
    have SP : ArithmeticFunction.sigma 1 p=p+1 := by
      simpa [pow_one,Finset.sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) P)
    rw [SP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    dsimp [x,y]
    ring
  have PB2 : (b.totient:ℤ)=(x-1)*(y-1)*y^5 := by
    rw [B,Nat.totient_mul (((Nat.coprime_primes P Q).mpr PQ).pow_right _),
      Nat.totient_prime P,Nat.totient_prime_pow_succ Q]
    push_cast [Nat.cast_sub P.one_lt.le,Nat.cast_sub Q.one_lt.le]
    dsimp [x,y]
    ring
  have DB : defect b=2*y^5+(x+1)*(y^4+y^3+y^2+y+1) := by
    unfold defect
    rw [SB,PB2,BZ]
    ring
  have Jump := twice_odd_core_defect_jump a b ha hb N HT HS
  let J := y^4+y^3+y^2+y+1
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have Geom : (y-1)*J=y^5-1 := by dsimp [J]; ring
  have Upper : 8*defect a ≤ 17*y^5 := by
    change defect b=2*y^5+(x+1)*J at DB
    have W := mul_le_mul_of_nonneg_right (show 8*(x+1) ≤ y-1 by omega) J0
    nlinarith only [DB,Jump,Geom,W]
  have AL : 72*(a:ℤ) ≥ 17*4*(x*y^6) := by
    have S := mul_le_mul_of_nonneg_right (show 108 ≤ x by omega) (pow_nonneg Y0.le 6)
    have V := one_le_pow₀ (show (1:ℤ) ≤ y by omega) (n:=6)
    nlinarith only [S,V,DNZ,BZ]
  have Each (t : ℕ) (T : t∈a.primeFactors.erase r) : q ≤ 9*t := by
    obtain ⟨NE,TM⟩ := Finset.mem_erase.mp T
    have Pair := defect_pair_of_distinct_divisors a r t RM TM NE.symm
    have U := mul_le_mul_of_nonneg_left Upper (show 0 ≤ (r:ℤ)*(t:ℤ) by positivity)
    have V := mul_le_mul_of_nonneg_right R8 (show 0 ≤ (t:ℤ)*y^5 by positivity)
    have Large : 17*8*x*y^5*y ≤ 17*8*x*y^5*(9*(t:ℤ)) := by
      nlinarith only [Pair,U,V,AL]
    have K := le_of_mul_le_mul_left Large (show 0 < 17*8*x*y^5 by positivity)
    dsimp [y] at K
    exact_mod_cast K
  let s := a.primeFactors.erase r
  let v := ∏ t∈s,t
  have SC : s.card=7 := by dsimp [s]; rw [Finset.card_erase_of_mem RM,HC]
  have AV : r*v=a := by
    dsimp [v,s]
    exact (Finset.mul_prod_erase a.primeFactors (fun t : ℕ => t) RM).trans (Nat.prod_primeFactors_of_squarefree F)
  have Lower : q^7 ≤ 9^7*v := by
    have M := Finset.prod_le_prod' (fun t (T : t∈s) => Each t T)
    rwa [Finset.prod_const, Finset.prod_mul_distrib,Finset.prod_const,SC] at M
  have Mass : p*v ≤ a := by rw [←AV]; exact Nat.mul_le_mul_right _ MinP.le
  have H := calc
    p*q^7 ≤ p*(9^7*v) := Nat.mul_le_mul_left _ Lower
    _ = 9^7*(p*v) := by ring
    _ ≤ 9^7*a := Nat.mul_le_mul_left _ Mass
    _ ≤ 9^7*(p*q^6) := Nat.mul_le_mul_left _ (by omega)
  have HH : (p*q^6)*q ≤ (p*q^6)*9^7 := by
    rw [pow_succ q 6] at H
    simpa [mul_assoc,mul_left_comm,mul_comm] using H
  have Qcap := Nat.le_of_mul_le_mul_left HH (Nat.mul_pos P.pos (pow_pos Q.pos _))
  norm_num at Qcap
  omega

theorem normalized_reverse_sixth_no_squarefree (a p q : ℕ)
    (HA : Odd a) (P : p.Prime) (Q : q.Prime) (PQ : p ≠ q)
    (P8 : p%8=3) (Q4 : q%4=3) (B : a+6=p*q^6)
    (T : (a+6).totient=a.totient+12) (S : sg (a+6)=sg a+4)
    (F : Squarefree a) : False := by
  let b := a+6
  have Ha : a%2=1 := Nat.odd_iff.mp HA
  have Hb : b%2=1 := by dsimp [b]; omega
  have NN : 2*b=2*a+12 := by dsimp [b]; omega
  have R (z : ℕ) (Z : z%2=1) : Nat.Coprime 2 z :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by intro D; have := Nat.mod_eq_zero_of_dvd D; omega)
  have ST (z : ℕ) (Z : z%2=1) : sg (2*z)=3*sg z := by
    unfold sg
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (R z Z)]
    have V := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at V
    rw [V]
  have TT : (2*b).totient=(2*a).totient+12 := by
    rw [Nat.totient_mul (R a Ha),Nat.totient_mul (R b Hb)]
    simpa [Nat.totient_prime Nat.prime_two] using T
  have SS : sg (2*b)=sg (2*a)+12 := by rw [ST a Ha,ST b Hb]; dsimp [b]; omega
  have CB := (twice_odd_cores_one_mod_three_and_phi_zero a b Ha Hb NN TT SS).2.1
  have PN : p ≠ 3 := by
    intro E
    have D : 3∣b := by
      change 3∣a+6
      rw [B,E]
      exact dvd_mul_right 3 (q^6)
    have Z := Nat.mod_eq_zero_of_dvd D
    omega
  have QN : q ≠ 3 := by
    intro E
    have D : 3∣b := by
      change 3∣a+6
      rw [B,E]
      exact dvd_mul_of_dvd_right (by simpa using (pow_dvd_pow 3 (by decide : 1 ≤ 6))) p
    have Z := Nat.mod_eq_zero_of_dvd D
    omega
  exact twice_odd_reverse_sixth_no_squarefree a b p q Ha Hb NN TT SS P Q PQ
    (by omega) (by omega) B F

end A056777.Global

/-!
# Squarefree reverse sixth-power exclusion in A056777

This reduction rules out the squarefree smaller core when the larger core is
a prime times the sixth power of a distinct prime. It leaves the nonsquarefree
smaller core and the other exponent pairs as separate open hypotheses.

The proof bounds the smallest prime of the squarefree core using the totient
loss, then bounds its other seven factors from below using the divisor-sum
and totient excess. Multiplying the seven bounds contradicts the previously
derived lower bound on the repeated prime. This is not a proof of A056777.
-/
namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    ¬Squarefree u → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    Squarefree u → (j ≠ 3 ∨ d ≠ 1) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro h1 h2 u r s j d Ou U Pr Ps Ne R S J D E T Sig C
  by_cases F : Squarefree u
  · by_cases W : j=3 ∧ d=1
    · obtain ⟨rfl,rfl⟩ := W
      apply A056777.Global.normalized_reverse_sixth_no_squarefree u s r Ou Ps Pr Ne.symm S R ?_ T Sig F
      simpa [mul_comm] using E
    · apply h2 u r s j d Ou U Pr Ps Ne R S J D E T Sig C F
      by_cases Wj : j=3
      · exact Or.inr fun Wd => W ⟨Wj,Wd⟩
      · exact Or.inl Wj
  · exact h1 u r s j d Ou U Pr Ps Ne R S J D E T Sig C F

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1
