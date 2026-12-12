import FormalConjectures.OEIS.«56777»
import Mathlib

/-! # A056777: reduction to coprime odd cores -/

open scoped BigOperators

namespace A056777.Global


-- GlobalDeficit
private def sg (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def defect (n : ℕ) : ℤ := (sg n : ℤ)+n.totient-2*(n:ℤ)

private def lowerDefect (n : ℕ) : ℤ := (n:ℤ)-n.totient

private def upperDefect (n : ℕ) : ℤ := (sg n : ℤ)-n

private theorem upper_pos (n : ℕ) (hn : 1< n) : 0< upperDefect n := by
  have H : ({1,n}:Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have W := Finset.sum_le_sum_of_subset_of_nonneg H (fun x _ _ => Nat.zero_le x)
    (f:=fun x : ℕ => x)
  rw [Finset.sum_insert (by simpa using (show 1≠n by omega)),Finset.sum_singleton] at W
  rw [upperDefect,sg,ArithmeticFunction.sigma_one_apply]
  have K : (n:ℤ)<((∑ x ∈ n.divisors,x : ℕ):ℤ) := by exact_mod_cast (show n < ∑ x ∈ n.divisors,x by omega)
  linarith only [K]

private theorem lower_pos (n : ℕ) (hn : 1< n) : 0< lowerDefect n := by
  unfold lowerDefect
  have K : (n.totient:ℤ)<(n:ℤ) := by exact_mod_cast (Nat.totient_lt n hn)
  linarith only [K]

private theorem defect_coprime (a b : ℕ) (h : a.Coprime b) :
    defect (a*b)=(a:ℤ)*defect b+b*defect a+upperDefect a*upperDefect b+
      lowerDefect a*lowerDefect b := by
  unfold defect upperDefect lowerDefect sg
  rw [Nat.totient_mul h,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

private theorem defect_prime_pow (p k : ℕ) (hp : p.Prime) :
    defect (p^(k+1))=∑ j ∈ Finset.range k,(p:ℤ)^j := by
  unfold defect sg
  rw [Nat.totient_prime_pow_succ hp,ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  push_cast [Nat.cast_sub hp.one_lt.le]
  ring

private theorem base_cases (n : ℕ) :
    0≤ defect n ∧
    (defect n=0 → n≤1 ∨ n.Prime) ∧
    (defect n=1 → ∃ p : ℕ, p.Prime ∧ n=p^2) ∧
    (defect n=2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p*q) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => norm_num [defect,sg]
  | prime_pow p k hp =>
    rcases k with _|k
    · norm_num [defect,sg]
    · have E := defect_prime_pow p k hp
      change defect (p^(k+1))=_ at E
      rw [E]
      rcases k with _|k
      · simpa using And.intro (show (0:ℤ)≤0 by decide) (Or.inr hp)
      · rcases k with _|k
        · change (0:ℤ)≤(∑ j ∈ Finset.range 1,(p:ℤ)^j) ∧ _
          have U : (∑ j ∈ Finset.range 1,(p:ℤ)^j)=1 := by simp
          rw [U]
          exact ⟨by decide,fun h=>(by omega : False).elim,fun _=>⟨p,hp,rfl⟩,
            fun h=>(by omega : False).elim⟩
        · have P0 : (0:ℤ)≤ p := by positivity
          have P2 : (2:ℤ)≤ p := by exact_mod_cast hp.two_le
          have H : 0≤∑ j ∈ Finset.range k,(p:ℤ)^j :=
            Finset.sum_nonneg (fun j _=> pow_nonneg P0 j)
          have R : (3:ℤ)≤∑ j ∈ Finset.range (k+1+1),(p:ℤ)^j := by
            rw [← Finset.sum_range_reflect]
            rw [Finset.sum_range_succ,Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel]
            have H' : 0≤∑ x ∈ Finset.range k,(p:ℤ)^((k+1+1)-1-x) :=
              Finset.sum_nonneg (fun j _=> pow_nonneg P0 _)
            norm_num at *
            omega
          change 0≤(∑ j ∈ Finset.range (k+1+1),(p:ℤ)^j) ∧ _
          exact ⟨by omega,fun e=>(by omega : False).elim,
            fun e=>(by omega : False).elim,fun e=>(by omega : False).elim⟩
  | coprime a b ha hb h ab bb =>
    have A : (2:ℤ)≤ a := by exact_mod_cast ha
    have B : (2:ℤ)≤ b := by exact_mod_cast hb
    have U : (1:ℤ)≤ upperDefect a*upperDefect b :=
      mul_le_mul (show 1≤ upperDefect a from upper_pos a ha)
        (show 1≤ upperDefect b from upper_pos b hb) (by decide)
        (show 0≤ upperDefect a from (upper_pos a ha).le)
    have L : (1:ℤ)≤ lowerDefect a*lowerDefect b :=
      mul_le_mul (show 1≤ lowerDefect a from lower_pos a ha)
        (show 1≤ lowerDefect b from lower_pos b hb) (by decide)
        (show 0≤ lowerDefect a from (lower_pos a ha).le)
    have PA := mul_nonneg (by omega : (0:ℤ)≤ a) bb.1
    have PB := mul_nonneg (by omega : (0:ℤ)≤ b) ab.1
    have F := defect_coprime a b h
    refine ⟨by linarith only [F,PA,PB,U,L],fun e=>(by linarith only [F,PA,PB,U,L,e] : False).elim,
      fun e=>(by linarith only [F,PA,PB,U,L,e] : False).elim,?_⟩
    intro eq
    have NA : defect a=0 := by
      by_contra C
      have EA := mul_pos (show (0:ℤ)< b by omega) (show 0< defect a by omega)
      linarith only [PA,EA,U,L,F,eq]
    have NB : defect b=0 := by
      by_contra C
      have EB := mul_pos (show (0:ℤ)< a by omega) (show 0< defect b by omega)
      linarith only [PB,EB,U,L,F,eq]
    have Ha := (ab.2.1 NA).resolve_left (by omega)
    have Hb := (bb.2.1 NB).resolve_left (by omega)
    have Hne : a≠b := by
      rintro rfl
      have H : a.gcd a=1 := h
      rw [Nat.gcd_self] at H
      omega
    exact ⟨a,b,Ha,Hb,Hne,rfl⟩

private theorem small_defect_classification (n : ℕ) :
    0≤ defect n ∧ (defect n=0 → n≤1 ∨ n.Prime) ∧
    (defect n=1 → ∃ p : ℕ, p.Prime ∧ n=p^2) ∧
    (defect n=2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p*q) := base_cases n

private def productDefect (n : ℕ) : ℤ := (n:ℤ)^2-(sg n:ℤ)*n.totient


-- GlobalDeficitBound
private theorem upper_square_bounds_composite (n : ℕ) (hn : 1< n) (np : ¬n.Prime) :
    (n:ℤ)≤ upperDefect n^2 := by
  let p := n.minFac
  let k := n/p
  have P : 2≤ p := (Nat.minFac_prime (by omega : n≠1)).two_le
  have N : p*k=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have K : p≤ k := Nat.minFac_le_div (by omega) np
  have pk : k≤ n := by
    have H := Nat.le_mul_of_pos_left k (by omega : 0< p)
    omega
  have kl : k< n := by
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
  rw [Finset.sum_insert (by simpa using (show k≠n by omega)),Finset.sum_singleton] at T
  have R : (k:ℤ)≤ upperDefect n := by
    unfold upperDefect sg
    rw [ArithmeticFunction.sigma_one_apply]
    have W : (k:ℤ)+(n:ℤ)≤((∑ x ∈ n.divisors,x : ℕ):ℤ) := by exact_mod_cast T
    omega
  have J : n≤ k^2 := by
    rw [←N,pow_two]
    exact Nat.mul_le_mul_right k K
  have W := pow_le_pow_left₀ (show (0:ℤ)≤ k by positivity) R 2
  exact le_trans (by exact_mod_cast J) W

private theorem defect_coprime_composite_bound (a b : ℕ) (ha : 1< a)
    (hb : 1< b) (h : a.Coprime b) (na : ¬a.Prime) :
    27*(a:ℤ)*b≤4*defect (a*b)^3 := by
  let x := upperDefect a
  let y : ℤ := b
  have a0 : (0:ℤ)≤ a := by positivity
  have y0 : 0≤ y := by positivity
  have x0 : 0≤ x := (upper_pos a ha).le
  have F := defect_coprime a b h
  have A := (small_defect_classification a)
  have B := (small_defect_classification b)
  have A1 : 1≤ defect a := by
    by_contra! hA
    have e : defect a=0 := by omega
    exact na ((A.2.1 e).resolve_left (by omega))
  have BA := mul_le_mul_of_nonneg_left A1 y0
  have XB := mul_le_mul_of_nonneg_left
    (show 1≤ upperDefect b from upper_pos b hb) x0
  have LA := mul_nonneg (lower_pos a ha).le (lower_pos b hb).le
  have AB := mul_nonneg a0 B.1
  have H : x+y≤ defect (a*b) := by
    dsimp [x,y] at *
    nlinarith only [BA,XB,LA,AB,F]
  have C := pow_le_pow_left₀ (add_nonneg x0 y0) H 3
  have X := mul_le_mul_of_nonneg_right (upper_square_bounds_composite a ha na) y0
  have AM := mul_nonneg (add_nonneg (mul_nonneg (by decide : (0:ℤ)≤4) x0) y0)
    (sq_nonneg (x-2*y))
  change (a:ℤ)*y≤ x^2*y at X
  nlinarith only [AM,X,C]

private theorem defect_power_bound (p k : ℕ) (hp : p.Prime) :
    ((p^(k+3):ℕ):ℤ)≤ defect (p^(k+3))^3 := by
  have E := defect_prime_pow p (k+2) hp
  have J : (p:ℤ)^(k+1)≤ defect (p^(k+3)) := by
    rw [show k+3=k+2+1 by omega,E]
    apply Finset.single_le_sum (fun i hi=> pow_nonneg (by positivity) i)
    simp
  have H := pow_le_pow_left₀ (show (0:ℤ)≤(p:ℤ)^(k+1) by positivity) J 3
  rw [←pow_mul] at H
  have P : (1:ℤ)≤ p := by exact_mod_cast hp.one_lt.le
  have X := pow_le_pow_right₀ P (show k+3≤(k+1)*3 by omega)
  push_cast
  exact le_trans X H

private theorem large_defect_cubic_bound (n : ℕ) (hd : 3≤ defect n) :
    (n:ℤ)≤ defect n^3 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => norm_num [defect,sg] at hd
  | prime_pow p k hp =>
    have H : 3≤ k := by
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
        have H : 0≤(a:ℤ)*(b:ℤ) := by positivity
        nlinarith only [Z,H]
    · have Z := defect_coprime_composite_bound a b ha hb h pa
      push_cast
      have H : 0≤(a:ℤ)*(b:ℤ) := by positivity
      nlinarith only [Z,H]


-- GlobalDeficitPair
private theorem extract_specified_prime_power (n p : ℕ) (hp : p∈n.primeFactors) :
    ∃ k b : ℕ, n=p^(k+1)*b ∧ (p^(k+1)).Coprime b ∧
      n.primeFactors={p}∪b.primeFactors := by
  have P := Nat.prime_of_mem_primeFactors hp
  have HN : n≠0 := (Nat.mem_primeFactors.mp hp).2.2
  have D := P.factorization_pos_of_dvd HN (Nat.dvd_of_mem_primeFactors hp)
  let t := n.factorization p
  let a := p^t
  let b := n/a
  have dt : t≠0 := by dsimp [t]; omega
  have AD : a∣n := Nat.ordProj_dvd n p
  have PN : a*b=n := Nat.mul_div_cancel' AD
  have CP : a.Coprime b := by
    change (p^t).Coprime b
    rw [Nat.coprime_pow_left_iff (by omega : 0< t),Nat.Prime.coprime_iff_not_dvd P]
    change ¬p∣n/a
    rw [Nat.dvd_div_iff_mul_dvd AD,←Nat.pow_succ]
    exact Nat.pow_succ_factorization_not_dvd HN P
  have S : a.primeFactors={p} := Nat.primeFactors_prime_pow dt P
  have R : n.primeFactors={p}∪b.primeFactors := by rw [←PN,CP.primeFactors_mul,S]
  have K : t-1+1=t := by omega
  exact ⟨t-1,b,by rw [K]; exact PN.symm,by rw [K]; exact CP,R⟩

private theorem lower_prime_power_weight (p k : ℕ) (hp : p.Prime) :
    lowerDefect (p^(k+1))=(p:ℤ)^k := by
  unfold lowerDefect
  rw [Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  rw [pow_succ]
  ring

private theorem upper_prime_power_weight (p k : ℕ) (hp : p.Prime) :
    (p:ℤ)^k≤ upperDefect (p^(k+1)) := by
  have H := (small_defect_classification (p^(k+1))).1
  have L := lower_prime_power_weight p k hp
  unfold upperDefect lowerDefect defect at *
  linarith only [H,L]

private theorem defect_prime_square_times_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) : defect (p^2*q)=(q:ℤ)+2*p+1 := by
  have H := (Nat.coprime_primes hp hq).mpr hne
  have C : (p^2).Coprime q := (Nat.coprime_pow_left_iff (by decide : 0<(2:ℕ)) p q).mpr H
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


-- GlobalDeficitTwiceOddCore
private theorem sigma_mod_two_odd_power (p k : ℕ) (hp : p%2=1) :
    (∑ j ∈ Finset.range k,p^j)%2=k%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,hp,one_pow]
    omega

private theorem odd_core_odd_sigma_is_square (n : ℕ) (hn : n%2=1) (hs : sg n%2=1) :
    ∃ t : ℕ, n=t^2 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨1,by norm_num⟩
  | prime_pow_mul a p k hp ha hk ih =>
    have C : (p^k).Coprime a := by
      rw [Nat.coprime_pow_left_iff (by omega : 0< k),Nat.Prime.coprime_iff_not_dvd hp]
      exact ha
    have M := Nat.mul_mod (p^k) a 2
    have AP : a%2=1 := by
      by_contra H
      have E : a%2=0 := by omega
      simp [E,hn] at M
    have PP : p%2=1 := by
      by_contra H
      have E : p%2=0 := by omega
      rw [Nat.pow_mod,E,zero_pow (by omega : k≠0)] at M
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

private theorem square_mod_eight_odd (t : ℕ) (h : (t^2)%2=1) : (t^2)%8=1 := by
  have E := Nat.mod_mod_of_dvd t (show 2∣8 by decide)
  rw [Nat.pow_mod] at h ⊢
  have B : t%8<8 := Nat.mod_lt _ (by decide)
  generalize he : t%8=r at E B ⊢
  interval_cases r <;> norm_num at E ⊢
  all_goals rw [←E] at h; norm_num at h

private theorem twice_odd_exact_core_shifts (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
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

private theorem twice_odd_core_sigma_even (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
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

private theorem twice_odd_core_defect_jump (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) : defect b=defect a+4 := by
  obtain ⟨D,P,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  unfold defect
  omega

private theorem twice_odd_larger_core_not_two_primes (a b p q : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hp : p.Prime) (hq : q.Prime) : b≠p*q := by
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

private theorem weighted_two_divides_sigma_prime_pow (p e : ℕ) (hp : p.Prime) (ho : p%2=1) :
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

private theorem two_pow_weight_dvd_sigma (n : ℕ) (hn : n%2=1) :
    2^sigmaTwoWeight n ∣ sg n := by
  have HN : n≠0 := by omega
  unfold sg
  have E := Nat.multiplicative_factorization (ArithmeticFunction.sigma 1)
    (fun {_ _} h=> ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h) (by simp) HN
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

private theorem sigma_mod_eight_four_weight_bound (n : ℕ) (hn : n%2=1) (hs : sg n%8=4) :
    sigmaTwoWeight n≤2 := by
  by_contra! h
  have A : 8 ∣ 2^sigmaTwoWeight n := pow_dvd_pow 2 (show 3≤ sigmaTwoWeight n by omega)
  have := Nat.mod_eq_zero_of_dvd (A.trans (two_pow_weight_dvd_sigma n hn))
  omega

private theorem prod_is_one_mod_four (s : Finset ℕ) (f : ℕ→ℕ)
    (h : ∀ i∈s, f i%4=1) : (∏ i ∈ s,f i)%4=1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self _ _),
      ih (fun i hi=> h i (Finset.mem_insert_of_mem hi))]

private theorem mod_four_three_has_special_prime (n : ℕ) (hn : n%4=3) :
    ∃ p∈n.primeFactors, p%4=3 ∧ n.factorization p%2=1 := by
  by_contra! h
  have HN : n≠0 := by omega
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

private theorem sigma_mod_four_zero_of_self_mod_four_three (n : ℕ) (hn : n%4=3) : sg n%4=0 := by
  obtain ⟨p,hp,H1,H2⟩ := mod_four_three_has_special_prime n hn
  have W : oddExponentWeight p (n.factorization p)=2 := by simp [oddExponentWeight,H1,H2]
  have C : 2≤ sigmaTwoWeight n := by
    rw [← W]
    unfold sigmaTwoWeight
    exact Finset.single_le_sum (fun i _=> Nat.zero_le (oddExponentWeight i (n.factorization i))) hp
  have D : 4∣2^sigmaTwoWeight n := pow_dvd_pow 2 C
  exact Nat.mod_eq_zero_of_dvd (D.trans (two_pow_weight_dvd_sigma n (by omega)))

private theorem twice_odd_weight_obstruction (a b : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) :
    (sg a%8=4 ∧ sigmaTwoWeight a≤2 ∧ sg b%8=0) ∨
    (sg b%8=4 ∧ sigmaTwoWeight b≤2 ∧ sg a%8=0) := by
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


-- GlobalDeficitSigmaSeven
private theorem full_prime_power_unitary (n p : ℕ) (hn : n≠0) (hp : p.Prime) :
    ∃ t, n=p^(n.factorization p)*t ∧ (p^(n.factorization p)).Coprime t := by
  have D := Nat.ordProj_dvd n p
  let e := n.factorization p
  refine ⟨n/p^e,(Nat.mul_div_cancel' D).symm,?_⟩
  by_cases E : e=0
  · have HZ : n.factorization p=0 := E
    rw [HZ,pow_zero]
    exact Nat.coprime_one_left _
  · rw [Nat.coprime_pow_left_iff (by omega : 0< e),Nat.Prime.coprime_iff_not_dvd hp,
      Nat.dvd_div_iff_mul_dvd D,←Nat.pow_succ]
    exact Nat.pow_succ_factorization_not_dvd hn hp


-- GlobalDeficitSigmaPhiExact
private theorem odd_power_mod_two (p j : ℕ) (h : p%2=1) : p^j%2=1 := by
  rw [Nat.pow_mod,h,one_pow]; rfl

private theorem totient_of_odd_power (p j : ℕ) (hp : p.Prime) (hj : 0< j)
    (h : p%2=1) : (p^j).totient%4=(p-1)%4 := by
  rw [Nat.totient_prime_pow hp hj]
  have E := odd_power_mod_two p (j-1) h
  have P := hp.two_le
  rw [Nat.mul_mod]
  have A : p^(j-1)%4=1 ∨ p^(j-1)%4=3 := by omega
  have B : (p-1)%4=0 ∨ (p-1)%4=2 := by omega
  rcases A with X|X <;> rcases B with Y|Y <;> rw [X,Y]

private theorem odd_totient_two_exact_prime_power (n : ℕ) (hn : n%2=1) (ht : n.totient%4=2) :
    ∃ p j : ℕ, p.Prime ∧ p%4=3 ∧ 0< j ∧ n=p^j := by
  have A : n≠1 := by rintro rfl; simp at ht
  obtain ⟨p,hp,D⟩ := Nat.exists_prime_and_dvd A
  have N : n≠0 := by omega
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
    have T : 2< v := by omega
    obtain ⟨z,Z⟩ := Nat.totient_even T
    rw [F,Z] at ht
    omega
  exact ⟨p,_,hp,by have := hp.two_le; omega,J,by simpa [W] using R⟩


-- GlobalDeficitSigmaPhiPrimePower
private theorem sigma_geom_mod_four_of_one (p e : ℕ) (h : p%4=1) :
    (∑ j ∈ Finset.range e,p^j)%4=e%4 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,h,one_pow]
    omega


-- GlobalDeficitTwiceOddBothPowers
private theorem twice_odd_cores_not_both_prime_powers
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
  have PA : 0< A := pow_pos hp.pos _
  have PB : 0< B := pow_pos hq.pos _
  rw [pow_succ,pow_succ] at N
  change B*q=A*p+6 at N
  rw [Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hp] at T
  change B*(q-1)=A*(p-1)+12 at T
  have PE' : p-1+1=p := by have := hp.two_le; omega
  have QE' : q-1+1=q := by have := hq.two_le; omega
  have AN : A*p=A*(p-1)+A := by nth_rw 1 [←PE']; rw [Nat.mul_add,mul_one]
  have BN : B*q=B*(q-1)+B := by nth_rw 1 [←QE']; rw [Nat.mul_add,mul_one]
  have AB : A=B+6 := by omega
  have QP : p< q := by
    by_contra! R
    have H := Nat.mul_le_mul_left B R
    rw [AB,Nat.add_mul] at N
    omega
  have QP2 : p+2≤ q := by omega
  have BM := Nat.mul_le_mul_left B QP2
  rw [Nat.mul_add,Nat.mul_comm B 2] at BM
  rw [AB,Nat.add_mul] at N
  have Bound : 2*B≤6*p+6 := by omega
  have jsmall : j<2 := by
    by_contra! H
    have L : q^2≤ B := Nat.pow_le_pow_right hq.pos H
    have G : 3≤ p := by have := hp.two_le; omega
    nlinarith [Nat.mul_le_mul_right q QP2,Nat.mul_le_mul_left (p+2) QP2]
  have J0 : j=0 := by omega
  have H : A=7 := by
    have B1 : B=1 := by simp [B,J0]
    omega
  have I0 : i≠0 := by
    intro I
    simp [A,I] at H
  have D : p∣7 := H ▸ dvd_pow_self p I0
  have E := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd p D
  have E7 : p=7 := by have := hp.two_le; omega
  have hiTwo : 2 ≤ i := by omega
  have L := Nat.pow_le_pow_right hp.pos hiTwo
  change p^2≤ A at L
  rw [E7,H] at L
  contradiction


-- GlobalDeficitTwiceOddLowBand
private def passesSmallOddCore (a : ℕ) : Prop :=
  a%2=1 ∧ (a+6).totient=a.totient+12 ∧ sg (a+6)=sg a+4 ∧ defect a≤3

private instance (a : ℕ) : Decidable (passesSmallOddCore a) := by unfold passesSmallOddCore; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_core_table : ∀ i : Fin 169, ¬passesSmallOddCore (2*i.val+1) := by decide

private theorem twice_odd_lower_core_defect_at_least_four (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) : 4≤ defect a := by
  by_contra! L
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have E := twice_odd_core_defect_jump a b ha hb hN hPhi hSig
  have Z := (small_defect_classification a).1
  have U : 4≤ defect b := by omega
  have V : defect b≤7 := by omega
  have P := large_defect_cubic_bound b (by omega)
  have W := pow_le_pow_left₀ (show 0≤ defect b by omega) V 3
  norm_num at W
  let i : Fin 169 := ⟨a/2, by omega⟩
  have F : 2*i.val+1=a := by dsimp [i]; omega
  apply small_core_table i
  rw [F]
  rw [N] at T S
  exact ⟨ha,T,S,by omega⟩

private theorem twice_odd_smaller_core_not_two_primes (a b p q : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hp : p.Prime) (hq : q.Prime) : a≠p*q := by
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


-- GlobalDeficitTwiceOddPowerCongruences
private theorem sigma_prime_power_geometric_exact (p e : ℕ) (hp : p.Prime) :
    (p-1)*sg (p^e)+1=p^(e+1) := by
  unfold sg
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have H := hp.one_lt.le
  let f (k : ℕ) := ∑ j ∈ Finset.range k,p^j
  change (p-1)*f (e+1)+1=p^(e+1)
  have A (k : ℕ) : (p-1)*f k+1=p^k := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      have F : f (k+1)=f k+p^k := Finset.sum_range_succ _ _
      rw [F,Nat.mul_add,show (p-1)*f k+(p-1)*p^k+1=((p-1)*f k+1)+(p-1)*p^k by ac_rfl,
        ih]
      nth_rw 1 [←one_mul (p^k)]
      rw [←Nat.add_mul,show 1+(p-1)=p by omega,pow_succ']
  exact A _


-- GlobalDeficitPairMoment
private theorem upper_nonneg (n : ℕ) : 0≤ upperDefect n := by
  by_cases H : 1< n
  · exact (upper_pos n H).le
  · have F : n=0 ∨ n=1 := by omega
    rcases F with rfl|rfl <;> norm_num [upperDefect,sg]

private theorem lower_nonneg (n : ℕ) : 0≤ lowerDefect n := by
  have H : (n.totient:ℤ)≤(n:ℤ) := by exact_mod_cast Nat.totient_le n
  unfold lowerDefect
  omega


-- GlobalDeficitSingletonMass
private theorem lower_coprime (a b : ℕ) (h : a.Coprime b) :
    lowerDefect (a*b)=(a:ℤ)*lowerDefect b+b*lowerDefect a-
      lowerDefect a*lowerDefect b := by
  unfold lowerDefect
  rw [Nat.totient_mul h]
  push_cast
  ring


-- GlobalDeficitTwiceOddUpperCube
private theorem twice_odd_upper_core_not_cube (a p : ℕ) (hp : p.Prime)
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
  have C : ((p:ℤ)-3)^3≤((p:ℤ)-1)^3 :=
    pow_le_pow_left₀ (by omega) (by omega) 3
  have F : (p:ℤ)^3-((p:ℤ)-1)^3≥7 := by
    have G := mul_nonneg (show 0≤(p:ℤ)-2 by omega) (show 0≤(p:ℤ)+1 by omega)
    nlinarith only [G]
  omega


-- GlobalDeficitTwiceOddEitherCube
private theorem composite_unitary_defect_bound (n : ℕ) (hn : n≠0)
    (hPow : ∀ p k : ℕ, p.Prime → n≠p^k)
    (hTwo : ∀ p q : ℕ, p.Prime → q.Prime → n≠p*q) :
    27*(n:ℤ)≤4*defect n^3 := by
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
private theorem twice_odd_lower_core_not_cube (b p : ℕ) (hp : p.Prime)
    (ha : p^3%2=1) (hb : b%2=1)
    (hN : 2*b=2*p^3+12) (hPhi : (2*b).totient=(2*p^3).totient+12)
    (hSig : sg (2*b)=sg (2*p^3)+12) : False := by
  obtain ⟨N,T,_⟩ := twice_odd_exact_core_shifts (p^3) b ha hb hN hPhi hSig
  have P : p%2=1 := by
    by_contra H
    have X : p%2=0 := by omega
    rw [Nat.pow_mod,X] at ha
    contradiction
  have P7 : 7≤ p := by
    by_contra! H
    have PL := hp.two_le
    have K : p=3 ∨ p=5 := by omega
    rcases K with rfl|rfl
    · have NN : b=33 := by omega
      exact (show ¬(33:ℕ).totient=(3^3:ℕ).totient+12 by decide) (NN ▸ T)
    · have NN : b=131 := by omega
      exact (show ¬(131:ℕ).totient=(5^3:ℕ).totient+12 by decide) (NN ▸ T)
  have BPow (q k : ℕ) (hq : q.Prime) : b≠q^k := by
    intro E
    have K : k≠0 := by
      intro hk
      simp [hk] at E
      omega
    obtain ⟨j,J⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero K)
    rw [J,Nat.add_comm 1 j] at E
    have Q : q%2=1 := by
      rw [E,Nat.pow_mod] at hb
      by_contra H
      have X : q%2=0 := by omega
      rw [X,zero_pow (by omega : j+1≠0)] at hb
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
  have PQ : (7:ℤ)≤ p := by exact_mod_cast P7
  have M : (7*((p:ℤ)+5))^3≤(12*(p:ℤ))^3 :=
    pow_le_pow_left₀ (by omega) (by omega) 3
  rw [mul_pow,mul_pow] at M
  norm_num at M
  have Pos : 0≤(p:ℤ)^3 := by positivity
  linarith only [M,Pos,C,NZ]


-- GlobalDeficitTwiceOddPowerFactorBound
private theorem divisor_prime_times_lower_defect (n r : ℕ) (hr : r∈n.primeFactors) :
    (n:ℤ)≤(r:ℤ)*lowerDefect n := by
  obtain ⟨k,c,E,C,_⟩ := extract_specified_prime_power n r hr
  have P := Nat.prime_of_mem_primeFactors hr
  have L := lower_coprime (r^(k+1)) c C
  have A := lower_prime_power_weight r k P
  have S := lower_nonneg c
  rw [A] at L
  have Q : 0≤(r:ℤ)^k*((r:ℤ)-1)*lowerDefect c := by
    have W : (1:ℤ)≤ r := by exact_mod_cast P.one_lt.le
    exact mul_nonneg (mul_nonneg (by positivity) (by omega)) S
  push_cast at L
  rw [E,L]
  push_cast
  rw [pow_succ]
  have R : 0≤(r:ℤ) := by positivity
  nlinarith only [mul_nonneg R Q]

private theorem no_small_companion_prime (y p k r : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hr : r∈y.primeFactors) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : p+2≤ r := by
  have lo := lower_prime_power_weight p k hp
  have G := divisor_prime_times_lower_defect y r hr
  have D := Nat.dvd_of_mem_primeFactors hr
  have Rodd : r%2=1 := by
    by_contra H
    have V : r%2=0 := by omega
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
    omega
  by_contra! R
  have Rp : r≤ p := by omega
  have I : ¬p∣6 := by
    intro W
    have L := Nat.le_of_dvd (by decide : 0<6) W
    have F : p=5 := by omega
    rw [F] at W
    exact (by decide : ¬5∣6) W
  have DP : p∣p^(k+1) := dvd_pow_self p (by omega)
  have PP : (5:ℤ)≤ p := by exact_mod_cast p5
  have H0 : 0≤ lowerDefect y := lower_nonneg y
  have V : (p:ℤ)^2≤(p:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  rcases h with ⟨N,T⟩|⟨N,T⟩
  · have L : lowerDefect y=(p:ℤ)^k-6 := by unfold lowerDefect at lo ⊢; omega
    have Y : (y:ℤ)=(p:ℤ)^k*p+6 := by rw [N,pow_succ]; push_cast; ring
    have X := mul_le_mul_of_nonneg_right (show (r:ℤ)≤ p by exact_mod_cast Rp) H0
    rw [L,Y] at G
    rw [L] at X
    nlinarith only [G,X,PP]
  · have Ne : r≠p := by
      intro E
      subst r
      exact I ((Nat.dvd_add_iff_right D).mpr (N ▸ DP))
    have L : lowerDefect y=(p:ℤ)^k+6 := by unfold lowerDefect at lo ⊢; omega
    have Y : (y:ℤ)+6=(p:ℤ)^k*p := by
      exact_mod_cast (show y+6=p^k*p by rw [←N,pow_succ])
    have Z : (r:ℤ)≤(p:ℤ)-2 := by
      have W : r+2≤ p := by omega
      have WZ : (r:ℤ)+2≤ p := by exact_mod_cast W
      omega
    have X := mul_le_mul_of_nonneg_right Z H0
    have F := mul_nonneg (show 0≤(p:ℤ)-5 by omega) (show 0≤(p:ℤ)+2 by omega)
    rw [L] at G X
    nlinarith only [G,X,Y,V,F]

private theorem twice_odd_power_partner_prime_bound (y p k r : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hr : r∈y.primeFactors) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : p+2≤ r :=
  no_small_companion_prime y p k r hp p5 hk hr hy po h


-- GlobalDeficitTwiceOddPowerShape
private theorem phi_power_mod_four {p e : ℕ} (hp : p.Prime) (ho : p%2=1)
    (he : 0< e) : (p^e).totient%4=(p-1)%4 := by
  rw [Nat.totient_prime_pow hp he, Nat.mul_mod]
  have E : p^(e-1)%2=1 := by rw [Nat.pow_mod,ho,one_pow]; rfl
  have P := hp.two_le
  have A : p^(e-1)%4=1 ∨ p^(e-1)%4=3 := by omega
  have B : (p-1)%4=0 ∨ (p-1)%4=2 := by omega
  rcases A with X|X <;> rcases B with Y|Y <;> rw [X,Y]

private theorem twice_odd_prime_power_core_shape (a b p e : ℕ)
    (ha : a%2=1) (hb : b%2=1) (hp : p.Prime) (he : 0< e)
    (hN : 2*b=2*a+12) (hPhi : (2*b).totient=(2*a).totient+12)
    (hSig : sg (2*b)=sg (2*a)+12) (hx : a=p^e ∨ b=p^e) :
    p%4=1 ∧ e%4=3 ∧ 7≤ e := by
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have W := twice_odd_weight_obstruction a b ha hb hN hPhi hSig
  have Sa : sg a%4=0 := by rcases W with L|R <;> omega
  have Sb : sg b%4=0 := by rcases W with L|R <;> omega
  have X : p^e%2=1 := by rcases hx with H|H <;> rw [←H] <;> assumption
  have ho : p%2=1 := by
    by_contra H
    have H0 : p%2=0 := by omega
    rw [Nat.pow_mod,H0,zero_pow (by omega : e≠0)] at X
    omega
  have P : p%4=1 := by
    by_contra K
    have F := phi_power_mod_four hp ho he
    have hp2 := hp.two_le
    have U : (p^e).totient%4=2 := by omega
    rcases hx with L|R
    · have Ha : a.totient%4=2 := by simpa [L] using U
      obtain ⟨q,j,hq,hq4,hj,B⟩ := odd_totient_two_exact_prime_power b hb (by omega)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      rw [L,B] at hN hPhi hSig
      exact twice_odd_cores_not_both_prime_powers p q i k hp hq ho (by omega) hN hPhi hSig
    · have Hb : b.totient%4=2 := by simpa [R] using U
      obtain ⟨q,j,hq,hq4,hj,A⟩ := odd_totient_two_exact_prime_power a ha (by omega)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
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
private theorem power_partner_common_divisor_dvd_shift (y p k d : ℕ) (hp : p.Prime)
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

private theorem twice_odd_power_partner_squarefree (y p k : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hy : y%2=1) (po : p%2=1)
    (h : (y=p^(k+1)+6 ∧ y.totient=(p^(k+1)).totient+12) ∨
      (p^(k+1)=y+6 ∧ (p^(k+1)).totient=y.totient+12)) : Squarefree y := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro r hr R
  have D : r∣y := (dvd_mul_right r r).trans R
  have Dr : r∈y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,D,by omega⟩
  have Q : p+2≤ r := twice_odd_power_partner_prime_bound y p k r hp p5 hk Dr hy po h
  have E : r∣y.totient := by
    have H := Nat.totient_dvd_of_dvd R
    rw [←pow_two,Nat.totient_prime_pow_succ hr,pow_one] at H
    exact (dvd_mul_right r _).trans H
  have F := power_partner_common_divisor_dvd_shift y p k r hp D E h
  rcases hr.dvd_mul.mp F with C|C
  · have := Nat.le_of_dvd (by decide : 0<6) C
    omega
  · have := Nat.le_of_dvd (by omega : 0< p+1) C
    omega


-- GlobalDeficitTwiceOddLowerPowerClosed
private theorem telescoping_geom (p : ℤ) (k : ℕ) :
    (p-1)*(∑ j ∈ Finset.range k,p^j)=p^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

private theorem product_defect_prime_power (p k : ℕ) (hp : p.Prime) :
    productDefect (p^(k+1))=(p:ℤ)^k := by
  unfold productDefect sg
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  have H := telescoping_geom (p:ℤ) (k+1+1)
  rw [pow_succ (p:ℤ) (k+1),pow_succ (p:ℤ) k] at H
  rw [pow_succ (p:ℤ) k]
  nlinarith only [congrArg (fun x : ℤ => (p:ℤ)^k*x) H]

private theorem product_defect_nonneg (n : ℕ) : 0≤ productDefect n := by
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
    have H := mul_le_mul (show (↑(ArithmeticFunction.sigma 1 a):ℤ)*a.totient≤(a:ℤ)^2 by omega)
      (show (↑(ArithmeticFunction.sigma 1 b):ℤ)*b.totient≤(b:ℤ)^2 by omega)
      (by positivity) (by positivity)
    nlinarith only [H]

private theorem twice_odd_lower_core_not_prime_power (b p k : ℕ) (hp : p.Prime)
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
  have U : (p:ℤ)^k≤ upperDefect a := upper_prime_power_weight p k hp
  have D := product_defect_nonneg b
  unfold lowerDefect at L
  unfold upperDefect at U
  have E : 0≤(a.totient:ℤ) := by positivity
  have X : 0≤(p:ℤ)^k := by positivity
  linarith only [H,Q,L,U,D,E,X]


-- ThreeDeepExclusion2130
private def ThreeMomentJump2130 (x y h g : ℕ) (s : ℤ) : Prop :=
  (x:ℤ)-(y:ℤ)=(h:ℤ)*s ∧ (x.totient:ℤ)-(y.totient:ℤ)=12*s ∧ (sg x:ℤ)-(sg y:ℤ)=(g:ℤ)*s

private theorem three_deep_shape2130 (x y h g : ℕ) (s : ℤ)
    (X : 9∣x) (HG : (h=12 ∧ g=12) ∨ (h=6 ∧ g=4)) (S : s=1 ∨ s= -1)
    (H : ThreeMomentJump2130 x y h g s) :
    3∣y ∧ ¬9∣y := by
  have E := H.1
  rcases HG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases S with rfl|rfl <;> norm_num at E <;> omega


-- ThreeFirstPower2130
private theorem three_first_power_lower_impossible2130 (q k y : ℕ) (Q : q.Prime)
    (Q3 : q≠3) (Z3 : q^(k+1)%3=1)
    (H : ThreeMomentJump2130 (3*q^(k+1)) y 12 12 (-1)) : False := by
  let z:=q^(k+1)
  let w:=z+4
  have E : y=3*w := by
    have D:=H.1
    change ((3*z:ℕ):ℤ)-(y:ℤ)=12*(-1) at D
    unfold w
    omega
  have C : (3:ℕ).Coprime z := ((Nat.coprime_primes Nat.prime_three Q).mpr Q3.symm).pow_right _
  have W3 : ¬3∣w := by unfold w; change z%3=1 at Z3; omega
  have Cw : (3:ℕ).Coprime w := Nat.prime_three.coprime_iff_not_dvd.mpr W3
  have P₃ : Nat.totient 3=2 := by decide
  have S₃ : sg 3=4 := by decide
  have P : (w.totient:ℤ)=(z.totient:ℤ)+6 := by
    have D := H.2.1
    change ((3*z:ℕ).totient:ℤ)-(y.totient:ℤ)=12*(-1) at D
    rw [E,Nat.totient_mul C,Nat.totient_mul Cw,P₃] at D
    omega
  have S : (sg w:ℤ)=(sg z:ℤ)+3 := by
    have D := H.2.2
    change (sg (3*z):ℤ)-(sg y:ℤ)=12*(-1) at D
    have ED : sg (3*z)=sg 3*sg z := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
    have EY : sg y=sg 3*sg w := by rw [E]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime Cw
    rw [ED,EY,S₃] at D
    omega
  have D := product_defect_prime_power q k Q
  change productDefect z=(q:ℤ)^k at D
  unfold productDefect at D
  have B := product_defect_nonneg w
  unfold productDefect at B
  rw [P,S] at B
  have F : (z.totient:ℤ)=(z:ℤ)-(q:ℤ)^k := by
    unfold z
    rw [Nat.totient_prime_pow_succ Q]
    push_cast [Nat.cast_sub Q.one_lt.le]
    rw [pow_succ (q:ℤ) k]
    ring
  have G : (z:ℤ)+(q:ℤ)^k≤(sg z:ℤ) := by
    unfold z sg
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Q,Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    have L : (0:ℤ)≤((∑ a∈Finset.range k, q^a:ℕ):ℤ) := by positivity
    push_cast at L
    linarith only [L]
  have V : (w:ℤ)=(z:ℤ)+4 := by unfold w; push_cast; ring
  have Z0 : (0:ℤ)≤ z := by positivity
  have Q0 : (0:ℤ)≤(q:ℤ)^k := by positivity
  rw [V,F] at B
  rw [F] at D
  nlinarith only [B,D,G,Z0,Q0]


-- ThreeFourCofactor2130
private theorem three_four_cofactor_rows2130 (x y u v k : ℕ) (s : ℤ)
    (X : x=2^(k+2)*u) (Y : y=4*v) (UO : u%2=1) (VO : v%2=1)
    (H : ThreeMomentJump2130 x y 12 12 s) :
    let T:ℤ:=(2:ℤ)^k
    T*(u:ℤ)-(v:ℤ)=3*s ∧ T*(u.totient:ℤ)-(v.totient:ℤ)=6*s ∧
      (8*T-1)*(sg u:ℤ)-7*(sg v:ℤ)=12*s := by
  let T:ℤ:=(2:ℤ)^k
  have C : ((2:ℕ)^(k+2)).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
  have E : (4:ℕ).Coprime v :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
  have A : (x:ℤ)=4*T*(u:ℤ) := by
    rw [X]; unfold T
    push_cast
    rw [pow_add (2:ℤ) k 2]
    ring
  have B : (y:ℤ)=4*(v:ℤ) := by rw [Y]; push_cast; rfl
  have EP : x.totient=(2:ℕ)^k*2*u.totient := by
    rw [X,Nat.totient_mul C,Nat.totient_prime_pow_succ Nat.prime_two,pow_succ (2:ℕ) k]
    norm_num
  have FP : y.totient=2*v.totient := by
    rw [Y,Nat.totient_mul E,show Nat.totient 4=2 by decide]
  have ES : sg x=sg ((2:ℕ)^(k+2))*sg u := by
    rw [X]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  have FS : sg y=7*sg v := by
    have E0 : sg (4*v)=sg 4*sg v := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime E
    rw [Y,E0,show sg 4=7 by decide]
  have G : (sg ((2:ℕ)^(k+2)):ℤ)=8*T-1 := by
    have V := congrArg (fun m:ℕ=>(m:ℤ)) (sigma_prime_power_geometric_exact 2 (k+2) Nat.prime_two)
    push_cast at V
    change 1*(sg ((2:ℕ)^(k+2)):ℤ)+1=(2:ℤ)^(k+3) at V
    rw [pow_add (2:ℤ) k 3] at V
    unfold T
    norm_num at V
    linarith only [V]
  obtain ⟨D,P,S⟩:=H
  rw [A,B] at D
  norm_num at D
  rw [EP,FP] at P
  rw [ES,FS] at S
  push_cast at P S
  change T*2*(u.totient:ℤ)-2*(v.totient:ℤ)=12*s at P
  rw [G] at S
  change T*(u:ℤ)-(v:ℤ)=3*s ∧ T*(u.totient:ℤ)-(v.totient:ℤ)=6*s ∧ _
  exact ⟨by linarith only [D],by linarith only [P],S⟩

private theorem three_int_pow_mod_eight2130 (j : ℕ) :
    (3:ℤ)^j%8=if j%2=0 then 1 else 3 := by
  induction j with
  | zero=> rfl
  | succ k H=>
    rw [pow_succ,Int.mul_emod,H]
    by_cases C : k%2=0
    · have R : ¬(k+1)%2=0 := by omega
      rw [if_pos C,if_neg R]
      decide
    · have R : (k+1)%2=0 := by omega
      rw [if_neg C,if_pos R]
      decide

private theorem three_four_v2_normalized_closed2130 (u v k : ℕ) (s : ℤ)
    (UO : u%2=1) (VO : v%2=1) (U3 : 3∣u) (V3 : 3∣v) (K : 1≤ k)
    (S : s=1 ∨ s= -1)
    (Mass : (2:ℤ)^k*(u:ℤ)-(v:ℤ)=3*s)
    (Phi : (2:ℤ)^k*(u.totient:ℤ)-(v.totient:ℤ)=6*s)
    (Sig : (8*(2:ℤ)^k-1)*(sg u:ℤ)-7*(sg v:ℤ)=12*s) : False := by
  let T:ℤ:=(2:ℤ)^k
  have TD : (2:ℤ)∣T := dvd_pow_self 2 (by omega)
  have UT : Even u.totient := Nat.totient_even (by omega)
  have Vp : v.totient%4=2 := by
    obtain ⟨a,A⟩:=TD
    obtain ⟨b,B⟩:=UT
    change T*(u.totient:ℤ)-(v.totient:ℤ)=6*s at Phi
    rw [A,B] at Phi
    push_cast at Phi
    have E : 4*(a*(b:ℤ))-(v.totient:ℤ)=6*s := by linarith only [Phi]
    rcases S with rfl|rfl <;> omega
  obtain ⟨q,j,QP,_,J,E⟩:=odd_totient_two_exact_prime_power v VO Vp
  have Q : q=3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three QP).mp
    (Nat.prime_three.dvd_of_dvd_pow (E ▸ V3)) |>.symm
  subst q
  by_cases J1 : j=1
  · subst j
    have V : v=3 := by simpa using E
    rw [V] at Mass
    rw [V,show Nat.totient 3=2 by decide] at Phi
    rcases S with rfl|rfl
    · change T*(u:ℤ)-3=3 at Mass
      change T*(u.totient:ℤ)-2=6 at Phi
      have L := mul_le_mul_of_nonneg_left (show (u.totient:ℤ)≤ u by exact_mod_cast Nat.totient_le u) (by unfold T; positivity : 0≤ T)
      omega
    · change T*(u:ℤ)-3=3*(-1) at Mass
      have L : (0:ℤ)< T*(u:ℤ) := by unfold T; exact mul_pos (by positivity) (by omega)
      omega
  have J2 : 2≤ j := by omega
  have V9 : (9:ℕ)∣v := by rw [E]; exact pow_dvd_pow 3 J2
  obtain ⟨z,Z⟩:=U3
  have Z3 : ¬3∣z := by
    intro I
    have U9 : (9:ℕ)∣u := by rw [Z]; exact Nat.mul_dvd_mul_left _ I
    obtain ⟨a,A⟩:=U9
    obtain ⟨b,B⟩:=V9
    rw [A,B] at Mass
    push_cast at Mass
    have D : 9*(T*(a:ℤ)-(b:ℤ))=3*s := by unfold T; linear_combination Mass
    rcases S with rfl|rfl <;> omega
  have ZO : z%2=1 := by omega
  have CZ : (3:ℕ).Coprime z := Nat.prime_three.coprime_iff_not_dvd.mpr Z3
  have Vφ : (v.totient:ℤ)=2*(3:ℤ)^(j-1) := by
    rw [E,Nat.totient_prime_pow Nat.prime_three J]
    push_cast
    ring
  have Vσ : 2*(sg v:ℤ)+1=(3:ℤ)^(j+1) := by
    rw [E]
    exact_mod_cast sigma_prime_power_geometric_exact 3 j Nat.prime_three
  have Uφ : (u.totient:ℤ)=2*(z.totient:ℤ) := by
    rw [Z,Nat.totient_mul CZ,show Nat.totient 3=2 by decide]
    push_cast
    rfl
  have Uσ : (sg u:ℤ)=4*(sg z:ℤ) := by
    have E0 : sg (3*z)=sg 3*sg z := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime CZ
    rw [Z,E0,show sg 3=4 by decide]
    push_cast
    rfl
  have JS : (3:ℤ)^(j+1)%8=1 := by
    rw [Uσ] at Sig
    have V : 7*((3:ℤ)^(j+1)-1)=8*((8*T-1)*(sg z:ℤ)-3*s) := by
      unfold T
      linear_combination -2*Sig-7*Vσ
    omega
  have JO : j%2=1 := by
    rw [three_int_pow_mod_eight2130] at JS
    split at JS <;> omega
  have W4 : (3:ℤ)^(j-1)%4=1 := by
    have A := three_int_pow_mod_eight2130 (j-1)
    rw [if_pos (by omega : (j-1)%2=0)] at A
    omega
  have NF : T*(z:ℤ)-(3:ℤ)^(j-1)=s := by
    rw [Z,E] at Mass
    push_cast at Mass
    have Epow : (3:ℤ)^j=3*(3:ℤ)^(j-1) := by
      rw [←pow_succ',show j-1+1=j by omega]
    rw [Epow] at Mass
    unfold T
    linarith only [Mass]
  have TF : T*(z.totient:ℤ)-(3:ℤ)^(j-1)=3*s := by
    rw [Uφ,Vφ] at Phi
    unfold T
    linarith only [Phi]
  have Z1 : 2< z := by
    by_contra! R
    have ZZ : z=1 := by omega
    rw [ZZ,Nat.totient_one] at TF
    rw [ZZ] at NF
    rcases S with rfl|rfl <;> norm_num at TF NF <;> omega
  have Eφ : Even z.totient := Nat.totient_even Z1
  have SG : s=1 := by
    obtain ⟨a,A⟩:=TD
    obtain ⟨b,B⟩:=Eφ
    rw [A,B] at TF
    push_cast at TF
    have E4 : 4*(a*(b:ℤ))-(3:ℤ)^(j-1)=3*s := by linarith only [TF]
    rcases S with rfl|rfl
    · rfl
    · omega
  have L := mul_le_mul_of_nonneg_left (show (z.totient:ℤ)≤ z by exact_mod_cast Nat.totient_le z) (by unfold T; positivity : 0≤ T)
  omega


-- ThreeFourGlobal2130
private theorem three_no_four_times_high_pair2130 (x y : ℕ) (s : ℤ)
    (X8 : 8∣x) (Xp : 0< x) (Y4 : 4∣y) (Y8 : ¬8∣y)
    (X3 : 3∣x) (Y3 : 3∣y) (S : s=1 ∨ s= -1)
    (H : ThreeMomentJump2130 x y 12 12 s) : False := by
  let i:=x.factorization 2
  let u:=x/2^i
  have D (k : ℕ) : 2^k∣x ↔ k ≤ i := Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
  have I : 3 ≤ i := (D 3).mp X8
  have E : x=2^i*u := (Nat.mul_div_cancel' ((D i).mpr le_rfl)).symm
  have UO : u%2=1 := by
    by_contra! R
    have B : (2:ℕ)^(i+1)∣x := by
      rw [E,pow_succ]
      exact Nat.mul_dvd_mul_left _ (by omega : 2∣u)
    have V := (D (i+1)).mp B
    omega
  have U3 : 3∣u := by
    rw [E] at X3
    rcases Nat.prime_three.dvd_mul.mp X3 with A|B
    · have C := Nat.prime_three.dvd_of_dvd_pow A
      exact (by decide : ¬(3:ℕ)∣2) C |>.elim
    · exact B
  obtain ⟨v,V⟩:=Y4
  have VO : v%2=1 := by omega
  have V3 : 3∣v := by omega
  have J : i-2+2=i := by omega
  have F : x=2^(i-2+2)*u := by rwa [J]
  obtain ⟨A,B,C⟩:=three_four_cofactor_rows2130 x y u v (i-2) s F V UO VO H
  exact three_four_v2_normalized_closed2130 u v (i-2) s UO VO U3 V3 (by omega) S A B C

private theorem three_no_four_times_common_pair2130 (n m : ℕ)
    (Np : 0< n) (N3 : 3∣n) (N4 : 4∣n)
    (M : m=n+12) (P : m.totient=n.totient+12) (S : sg m=sg n+12) : False := by
  have M3 : 3∣m := by omega
  have M4 : 4∣m := by omega
  by_cases N8 : 8∣n
  · have M8 : ¬8∣m := by omega
    apply three_no_four_times_high_pair2130 n m (-1) N8 Np M4 M8 N3 M3 (Or.inr rfl)
    unfold ThreeMomentJump2130
    omega
  · have M8 : 8∣m := by omega
    apply three_no_four_times_high_pair2130 m n 1 M8 (by omega) N4 N8 M3 N3 (Or.inl rfl)
    unfold ThreeMomentJump2130
    omega


-- FourNoThree2130
private theorem four_prime_cofactor_excluded2130 (u v q e k : ℕ) (s : ℤ)
    (QP : q.Prime) (Q4 : q%4=3) (Q3 : q≠3) (V : v=q^(e+1))
    (K : 1≤ k) (S : s=1 ∨ s= -1)
    (N : (2:ℤ)^k*(u:ℤ)-(v:ℤ)=3*s)
    (P : (2:ℤ)^k*(u.totient:ℤ)-(v.totient:ℤ)=6*s)
    (SG : (8*(2:ℤ)^k-1)*(sg u:ℤ)-7*(sg v:ℤ)=12*s) : False := by
  let T:ℤ:=(2:ℤ)^k
  let A:=8*T-1
  let X:ℤ:=q
  let Y:ℤ:=(q:ℤ)^e
  let c:ℤ:=if s=1 then 24 else 0
  let E:ℤ:=15*(v.totient:ℤ)+14*(sg v:ℤ)-30*(v:ℤ)+c
  change T*(u:ℤ)-(v:ℤ)=3*s at N
  change T*(u.totient:ℤ)-(v.totient:ℤ)=6*s at P
  change A*(sg u:ℤ)-7*(sg v:ℤ)=12*s at SG
  have TB : 2≤ T := by unfold T; exact (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) K)
  have D0 : 0≤ defect u := (small_defect_classification u).1
  have D : A*T*defect u=A*((v.totient:ℤ)-2*(v:ℤ))+7*T*(sg v:ℤ)+12*T*s := by
    unfold A defect at *
    linear_combination (8*T-1)*P+T*SG-2*(8*T-1)*N
  have A0 : 0 < A := by unfold A; omega
  have D1 : 0≤ A*T*defect u := mul_nonneg (mul_nonneg A0.le (by omega)) D0
  have C : 180*T*s≤ c*A := by
    rcases S with rfl|rfl <;> norm_num [c,A] <;> linarith
  have G : 15*(7*T)*(sg v:ℤ)≤14*A*(sg v:ℤ) := by
    have I : 15*(7*T)≤14*A := by unfold A; omega
    exact mul_le_mul_of_nonneg_right I (by positivity)
  have EN : 0≤ E := by
    apply (mul_nonneg_iff_of_pos_left A0).mp
    unfold E
    nlinarith only [D,D1,C,G]
  have Q7 : 7≤ q := by have :=QP.two_le; omega
  have X7 : (7:ℤ)≤ X := by unfold X; exact_mod_cast Q7
  have Pq : (v.totient:ℤ)=(v:ℤ)-Y := by
    rw [V,Nat.totient_prime_pow_succ QP]
    push_cast [Nat.cast_sub QP.one_lt.le]
    unfold Y
    rw [pow_succ (q:ℤ) e]
    ring
  have Zq : (X-1)*(sg v:ℤ)+1=X*(v:ℤ) := by
    rw [V]
    have L := congrArg (fun n : ℕ=>(n:ℤ)) (sigma_prime_power_geometric_exact q (e+1) QP)
    push_cast [Nat.cast_sub QP.one_lt.le] at L ⊢
    rw [pow_succ' (q:ℤ) (e+1)] at L
    exact L
  have VX : (v:ℤ)=X*Y := by rw [V]; push_cast; unfold X Y; rw [pow_succ']
  have Eq : (X-1)*E=c*(X-1)-(X^2-15)*Y-14 := by
    unfold E
    linear_combination 15*(X-1)*Pq+14*Zq+(15-X)*VX
  have Y1 : (1:ℤ)≤ Y := by unfold Y; exact one_le_pow₀ (by omega : (1:ℤ)≤(q:ℤ))
  have V0 : 0≤(X-1)*E := mul_nonneg (by omega) EN
  have B0 : 0≤ X^2-15 := by nlinarith only [X7,sq_nonneg (X-7)]
  have Cmax : c≤24 := by unfold c; split <;> decide
  have CM := mul_le_mul_of_nonneg_right Cmax (show 0≤ X-1 by omega)
  rcases S with rfl|rfl
  swap
  · have C0 : c=0 := by decide
    rw [C0] at Eq
    nlinarith only [Eq,V0,mul_nonneg B0 (show 0≤ Y by omega)]
  by_cases Q24 : 24≤ q
  · have X24 : (24:ℤ)≤ X := by unfold X; exact_mod_cast Q24
    have G0 : 24*(X-1)< X^2-1 := by nlinarith only [X24,sq_nonneg (X-24)]
    have L := mul_le_mul_of_nonneg_left Y1 B0
    nlinarith only [Eq,V0,CM,G0,L]
  by_cases E0 : e=0
  swap
  · have Y7 : 7≤ Y := by
      unfold Y
      have R := pow_le_pow_right₀ (show (1:ℤ)≤ q by omega) (show 1≤ e by omega)
      rw [pow_one] at R
      omega
    have E1 : 24*(X-1)<7*(X^2-15) := by nlinarith only [X7,sq_nonneg (X-7)]
    have E2 := mul_le_mul_of_nonneg_left Y7 B0
    nlinarith only [Eq,V0,CM,E1,E2]
  have Vq : v=q := by rw [V,E0]; simp
  have Nz : T*(u:ℤ)=(q:ℤ)+3 := by rw [Vq] at N; omega
  have Tk : k=1 := by
    by_contra! L
    have T4 : (4:ℤ)∣T := by unfold T; exact pow_dvd_pow 2 (show 2≤ k by omega)
    have D4 : (4:ℤ)∣T*(u:ℤ) := dvd_mul_of_dvd_left T4 _
    rw [Nz] at D4
    omega
  have Tu : T=2 := by simp [T,Tk]
  rw [Vq,Tu] at N
  unfold A at SG
  rw [Vq,Tu] at SG
  have Qs : q=7 ∨ q=11 ∨ q=19 ∨ q=23 := by
    have L : q≠15 := fun H=>(by decide : ¬Nat.Prime 15) (H ▸ QP)
    omega
  rcases Qs with rfl|rfl|rfl|rfl
  · have U : u=5 := by omega
    rw [U] at SG
    exact (by decide : ¬((8*2-1:ℤ)*(sg 5:ℤ)-7*(sg 7:ℤ)=12*1)) SG
  · have U : u=7 := by omega
    rw [U] at SG
    exact (by decide : ¬((8*2-1:ℤ)*(sg 7:ℤ)-7*(sg 11:ℤ)=12*1)) SG
  · have U : u=11 := by omega
    rw [U] at SG
    exact (by decide : ¬((8*2-1:ℤ)*(sg 11:ℤ)-7*(sg 19:ℤ)=12*1)) SG
  · have U : u=13 := by omega
    rw [U] at SG
    exact (by decide : ¬((8*2-1:ℤ)*(sg 13:ℤ)-7*(sg 23:ℤ)=12*1)) SG


-- ThreeSingletonPair2130
private theorem mod_four_three_power_even2130 (p j : ℕ) (P : p%4=3) (J : p^j%4=1) :
    j%2=0 := by
  by_contra! D
  have E : j=2*(j/2)+1 := by omega
  have A : p^2%4=1 := by rw [Nat.pow_mod,P]
  rw [E,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,A,one_pow,P] at J
  omega

private theorem mod_four_one_phi_two_square2130 (n : ℕ)
    (O : n%2=1) (N : n%4=1) (P : n.totient%4=2) : ∃ t, n=t^2 := by
  obtain ⟨q,j,QP,Q4,_,E⟩:=odd_totient_two_exact_prime_power n O P
  have J := mod_four_three_power_even2130 q j Q4 (by rwa [←E])
  refine ⟨q^(j/2),?_⟩
  rw [←pow_mul,show j/2*2=j by omega,←E]

private theorem square_non_two_mod_three2130 (n : ℕ) (N : n%3=2) : ¬∃ r, n=r^2 := by
  rintro ⟨r,rfl⟩
  rw [Nat.pow_mod] at N
  have L : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases L with A|B|C
  · rw [A] at N; omega
  · rw [B] at N; omega
  · rw [C] at N; omega

private theorem three_singleton_cores_no_pair2130 (u v : ℕ)
    (U : u%2=1) (U3 : ¬3∣u) (V3 : ¬3∣v)
    (N : v=u+4) (P : v.totient=u.totient+6) (S : sg v=sg u+3) : False := by
  have C : u%3=1 ∧ v%3=2 := by omega
  have V : v%2=1 := by omega
  have B : 2< u := by
    by_contra! F
    have H : u=1 := by omega
    subst u
    subst v
    exact (by decide : (5:ℕ).totient ≠ (1:ℕ).totient+6) P
  have VS : ¬∃ r, v=r^2 := square_non_two_mod_three2130 v C.2
  have Vσ : sg v%2=0 := by
    by_contra! L
    exact VS (odd_core_odd_sigma_is_square v V (by omega))
  obtain ⟨r,R⟩:=odd_core_odd_sigma_is_square u U (by omega)
  have U4 : u%4=1 := by
    have F := square_mod_eight_odd r (by rwa [←R])
    rw [←R] at F
    omega
  have V4 : v%4=1 := by omega
  have Q : Even u.totient := Nat.totient_even B
  have Vph : v.totient%4≠2 := fun X=> VS (mod_four_one_phi_two_square2130 v V V4 X)
  have Up : u.totient%4=2 := by
    obtain ⟨t,T⟩:=Q
    omega
  obtain ⟨q,j,QP,Q4,J,E⟩:=odd_totient_two_exact_prime_power u U Up
  have Q3 : q≠3 := by
    intro I
    apply U3
    rw [E,←I]
    exact dvd_pow_self q (by omega)
  obtain ⟨k,K⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  subst j
  have Cq : (3:ℕ).Coprime u := Nat.prime_three.coprime_iff_not_dvd.mpr U3
  have Cv : (3:ℕ).Coprime v := Nat.prime_three.coprime_iff_not_dvd.mpr V3
  have ZP : (3*u).totient+12=(3*v).totient := by
    rw [Nat.totient_mul Cq,Nat.totient_mul Cv,show Nat.totient 3=2 by decide,P]
    omega
  have ZS : sg (3*u)+12=sg (3*v) := by
    have A : sg (3*u)=sg 3*sg u := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime Cq
    have B : sg (3*v)=sg 3*sg v := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime Cv
    rw [A,B,show sg 3=4 by decide,S]
    omega
  apply three_first_power_lower_impossible2130 q k (3*v) QP Q3 (by rw [←E]; exact C.1)
  rw [←E]
  unfold ThreeMomentJump2130
  push_cast
  omega


-- ThreeWeightedCofactor2130
private theorem three_weighted_cofactor_rows2130 (x y z w k : ℕ) (s : ℤ)
    (X : x=3^(k+1)*z) (Y : y=3*w) (Z3 : ¬3∣z) (W3 : ¬3∣w)
    (H : ThreeMomentJump2130 x y 12 12 s) :
    let T:ℤ:=(3:ℤ)^k
    T*(z:ℤ)-(w:ℤ)=4*s ∧ T*(z.totient:ℤ)-(w.totient:ℤ)=6*s ∧
      (9*T-1)*(sg z:ℤ)-8*(sg w:ℤ)=24*s := by
  let T:ℤ:=(3:ℤ)^k
  have C : ((3:ℕ)^(k+1)).Coprime z := (Nat.prime_three.coprime_iff_not_dvd.mpr Z3).pow_left _
  have K : (3:ℕ).Coprime w := Nat.prime_three.coprime_iff_not_dvd.mpr W3
  have A : (x:ℤ)=3*T*(z:ℤ) := by rw [X]; unfold T; push_cast; rw [pow_succ]; ring
  have B : (y:ℤ)=3*(w:ℤ) := by rw [Y]; push_cast; rfl
  have EP : x.totient=(3:ℕ)^k*2*z.totient := by
    rw [X,Nat.totient_mul C,Nat.totient_prime_pow_succ Nat.prime_three]
  have FP : y.totient=2*w.totient := by
    rw [Y,Nat.totient_mul K,show Nat.totient 3=2 by decide]
  have ES : sg x=sg ((3:ℕ)^(k+1))*sg z := by
    rw [X]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  have FS : sg y=4*sg w := by
    have E0 : sg (3*w)=sg 3*sg w := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime K
    rw [Y,E0,show sg 3=4 by decide]
  have Q : 2*(sg ((3:ℕ)^(k+1)):ℤ)=9*T-1 := by
    have V := congrArg (fun m:ℕ=>(m:ℤ)) (sigma_prime_power_geometric_exact 3 (k+1) Nat.prime_three)
    push_cast at V
    change (2:ℤ)*(sg ((3:ℕ)^(k+1)):ℤ)+1=(3:ℤ)^(k+2) at V
    rw [pow_add (3:ℤ) k 2] at V
    unfold T
    norm_num at V
    linarith only [V]
  obtain ⟨D,P,S⟩:=H
  rw [A,B] at D
  norm_num at D
  rw [EP,FP] at P
  rw [ES,FS] at S
  push_cast at P S
  change T*2*(z.totient:ℤ)-2*(w.totient:ℤ)=12*s at P
  change T*(z:ℤ)-(w:ℤ)=4*s ∧ T*(z.totient:ℤ)-(w.totient:ℤ)=6*s ∧ _
  refine ⟨by linarith only [D],by linarith only [P],?_⟩
  have LS := congrArg (fun v:ℤ=> v*(sg z:ℤ)) Q
  nlinarith only [S,LS]

private theorem smaller_ternary_cofactor_prime_power_impossible2130
    (z w q e : ℕ) (T s : ℤ) (QP : q.Prime) (Q4 : q%4=3) (Q3 : q≠3)
    (W : w=q^(e+1)) (T3 : 3≤ T) (TD : (3:ℤ)∣T) (S : s=1 ∨ s= -1)
    (N : T*(z:ℤ)-(w:ℤ)=4*s) (P : T*(z.totient:ℤ)-(w.totient:ℤ)=6*s)
    (SG : (9*T-1)*(sg z:ℤ)-8*(sg w:ℤ)=24*s) : False := by
  let c:ℤ:=if s=1 then 10 else 0
  let A:=9*T-1
  let X:ℤ:=q
  let Y:ℤ:=(q:ℤ)^e
  let E:ℤ:=13*(w.totient:ℤ)+12*(sg w:ℤ)-26*(w:ℤ)+c
  have D0 : 0≤ defect z := (small_defect_classification z).1
  have D : A*T*defect z=A*((w.totient:ℤ)-2*(w:ℤ))+8*T*(sg w:ℤ)+(6*T+2)*s := by
    unfold A defect
    linear_combination (9*T-1)*P+T*SG-2*(9*T-1)*N
  have A0 : 0 < A := by unfold A; omega
  have D1 : 0≤ A*T*defect z := mul_nonneg (by positivity) D0
  have C : 13*(6*T+2)*s≤ c*A := by
    rcases S with rfl|rfl <;> norm_num [c,A] <;> linarith
  have G : 13*(8*T)*(sg w:ℤ)≤12*A*(sg w:ℤ) := by
    have I : 13*(8*T)≤12*A := by unfold A; omega
    exact mul_le_mul_of_nonneg_right I (by positivity)
  have EN : 0≤ E := by
    apply (mul_nonneg_iff_of_pos_left A0).mp
    unfold E
    nlinarith only [D,D1,C,G]
  have Q7 : 7≤ q := by have :=QP.two_le; omega
  have Pq : (w.totient:ℤ)=(w:ℤ)-Y := by
    rw [W,Nat.totient_prime_pow_succ QP]
    push_cast [Nat.cast_sub QP.one_lt.le]
    unfold Y
    rw [pow_succ (q:ℤ) e]
    ring
  have Zq : (X-1)*(sg w:ℤ)+1=X*(w:ℤ) := by
    rw [W]
    have K := congrArg (fun n : ℕ=>(n:ℤ)) (sigma_prime_power_geometric_exact q (e+1) QP)
    push_cast [Nat.cast_sub QP.one_lt.le] at K ⊢
    rw [pow_succ' (q:ℤ) (e+1)] at K
    exact K
  have WX : (w:ℤ)=X*Y := by rw [W]; push_cast; unfold X Y; rw [pow_succ']
  have Eq : (X-1)*E=c*(X-1)-(X^2-13)*Y-12 := by
    unfold E
    linear_combination 13*(X-1)*Pq+12*Zq+(13-X)*WX
  have X7 : (7:ℤ)≤ X := by unfold X; exact_mod_cast Q7
  have Y1 : (1:ℤ)≤ Y := by unfold Y; exact one_le_pow₀ (by omega : (1:ℤ)≤(q:ℤ))
  have V : 0≤(X-1)*E := mul_nonneg (by omega) EN
  have Cmax : c≤10 := by unfold c; split <;> decide
  have CM := mul_le_mul_of_nonneg_right Cmax (show 0≤ X-1 by omega)
  by_cases Q11 : 11≤ q
  · have X11 : (11:ℤ)≤ X := by unfold X; exact_mod_cast Q11
    have B : 10*(X-1)< X^2-13 := by nlinarith only [X11,sq_nonneg (X-11)]
    have B0 : 0≤ X^2-13 := by omega
    have L := mul_le_mul_of_nonneg_left Y1 B0
    nlinarith only [Eq,V,CM,B,L]
  · have Q7' : q=7 := by omega
    have XX : X=7 := by simp [X,Q7']
    by_cases J : e=0
    · have WW : w=7 := by rw [W,Q7',J]; decide
      have SS : s= -1 := by
        rcases S with rfl|rfl
        · have Div : (3:ℤ)∣T*(z:ℤ) := dvd_mul_of_dvd_left TD _
          rw [WW] at N
          omega
        · rfl
      have C0 : c=0 := by simp [c,SS]
      have YY : Y=1 := by simp [Y,J]
      rw [XX,C0,YY] at Eq
      rw [XX] at V
      nlinarith only [Eq,V]
    · have YY : 7≤ Y := by
        unfold Y
        rw [Q7']
        exact (by decide : (7:ℤ)=(7:ℤ)^1).le.trans (pow_le_pow_right₀ (by decide) (by omega))
      rw [XX] at Eq V CM
      nlinarith only [Eq,V,CM,YY]


-- GlobalDeficitSquarefreeProductLower
private theorem product_defect_prime_complement (r t : ℕ) (hr : r.Prime) (hc : r.Coprime t) :
    (t:ℤ)^2 ≤ productDefect (r*t) := by
  have B := product_defect_nonneg t
  have E := product_defect_prime_power r 0 hr
  norm_num [pow_one] at E
  unfold productDefect sg at B E ⊢
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc]
  push_cast
  have P : 0≤(r:ℤ)^2-1 := by
    have H : (2:ℤ)≤ r := by exact_mod_cast hr.two_le
    nlinarith only [H,sq_nonneg ((r:ℤ)-2)]
  have F := mul_nonneg P B
  have K : (↑(ArithmeticFunction.sigma 1 r):ℤ)*r.totient=(r:ℤ)^2-1 := by linarith only [E]
  rw [show (↑(ArithmeticFunction.sigma 1 r):ℤ)*(↑(ArithmeticFunction.sigma 1 t))*
      ((r.totient:ℤ)*t.totient) =
      ((↑(ArithmeticFunction.sigma 1 r):ℤ)*r.totient) *
      ((↑(ArithmeticFunction.sigma 1 t):ℤ)*t.totient) by ring,K]
  nlinarith only [F]

private theorem squarefree_product_defect_at_least_min_prime_times
    (n : ℕ) (sf : Squarefree n) (H : 3≤ n.primeFactors.card) :
    (n.minFac:ℤ)*n≤ productDefect n := by
  have H1 : n≠1 := by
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
  have htF : 2≤ t.primeFactors.card := by
    rw [A,C.primeFactors_mul,hr.primeFactors] at H
    have W := Finset.card_union_le ({r}:Finset ℕ) t.primeFactors
    simp at W
    simp at H
    omega
  have L (p : ℕ) (hp : p∈t.primeFactors) : r≤ p := by
    have P := (Nat.prime_of_mem_primeFactors hp).two_le
    have T : p∣n := (Nat.dvd_of_mem_primeFactors hp).trans (A.symm ▸ dvd_mul_left t r)
    exact Nat.minFac_le_of_dvd P T
  have B : r^2≤ t := by
    calc
      _ ≤ r^t.primeFactors.card := Nat.pow_le_pow_right hr.pos htF
      _ = ∏ x ∈ t.primeFactors, r := by simp
      _ ≤ ∏ x ∈ t.primeFactors, x := by exact Finset.prod_le_prod' L
      _ = t := Nat.prod_primeFactors_of_squarefree ST
  have Z : (r:ℤ)^2≤ t := by exact_mod_cast B
  have G := product_defect_prime_complement r t hr C
  have W := mul_le_mul_of_nonneg_right Z (show 0≤(t:ℤ) by positivity)
  change (r:ℤ)*n≤ _
  rw [A]
  push_cast
  nlinarith only [G,W]


-- GlobalDeficitTwiceOddUpperPowerClosed
private theorem upper_prime_power_at_most_five_fourths (p k : ℕ) (hp : p.Prime) (h5 : 5≤ p) :
    4*upperDefect (p^(k+1))≤5*(p:ℤ)^k := by
  let n := p^(k+1)
  let X : ℤ := (p:ℤ)^k
  let S : ℤ := upperDefect n
  have P : 0< X := by dsimp [X]; exact pow_pos (by exact_mod_cast hp.pos) _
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
  have D : (5:ℤ)≤ p := by exact_mod_cast h5
  have Y := mul_nonneg (show 0≤(p:ℤ)-5 by omega) (show 0≤ S-X by
    have H := upper_prime_power_weight p k hp
    change X≤ S at H
    omega)
  change 4*S≤5*X
  nlinarith only [F,Y]

private theorem twice_odd_upper_core_not_prime_power (a p e : ℕ) (hp : p.Prime) (he : 0< e)
    (ha : a%2=1) (hb : p^e%2=1) (hN : 2*p^e=2*a+12)
    (hPhi : (2*p^e).totient=(2*a).totient+12) (hSig : sg (2*p^e)=sg (2*a)+12) : False := by
  obtain ⟨P,_,E⟩ := twice_odd_prime_power_core_shape a (p^e) p e ha hb hp he hN hPhi hSig
    (Or.inr rfl)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  let b := p^(k+1)
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts a b ha hb hN hPhi hSig
  have P5 : 5≤ p := by have := hp.two_le; omega
  have SFree := twice_odd_power_partner_squarefree a p k hp P5 (by omega) ha (by omega)
    (Or.inr ⟨N,T⟩)
  have A1 : 1< a := by
    have z := Nat.pow_le_pow_right hp.pos (show 2≤ k+1 by omega)
    change p^2≤ b at z
    have w := Nat.pow_le_pow_left P5 2
    omega
  have Card : 3≤ a.primeFactors.card := by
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
  have MZ : (7:ℤ)≤ a.minFac := by exact_mod_cast (show 7≤ a.minFac by omega)
  have M7 := mul_le_mul_of_nonneg_right MZ (show 0≤(a:ℤ) by positivity)
  have NZ : (b:ℤ)=(a:ℤ)+6 := by exact_mod_cast N
  have TZ : (b.totient:ℤ)=(a.totient:ℤ)+12 := by exact_mod_cast T
  have SZ : (sg b:ℤ)=(sg a:ℤ)+4 := by exact_mod_cast S
  have H : productDefect a=productDefect b+12*upperDefect b+4*(b.totient:ℤ)-12 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have F : productDefect b=(p:ℤ)^k := product_defect_prime_power p k hp
  have V : lowerDefect b=(p:ℤ)^k := lower_prime_power_weight p k hp
  have W : 4*upperDefect b≤5*(p:ℤ)^k := upper_prime_power_at_most_five_fourths p k hp P5
  unfold lowerDefect at V
  have PP : (5:ℤ)≤ p := by exact_mod_cast P5
  have PB : (b:ℤ)=(p:ℤ)*(p:ℤ)^k := by simp [b,pow_succ,mul_comm]
  have Pk : (25:ℤ)≤(p:ℤ)^k := by
    have A := Nat.pow_le_pow_left P5 2
    have B := Nat.pow_le_pow_right hp.pos (show 2≤ k by omega)
    exact_mod_cast (A.trans B)
  have X := mul_nonneg (show 0≤(p:ℤ)-5 by omega) (show 0≤(p:ℤ)^k by positivity)
  nlinarith only [LB,M7,NZ,H,F,V,W,PB,Pk,X]


-- GlobalDeficitTwiceOddThreeExact
private theorem twice_odd_exact_three_cores_force_upper_square (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) :
    v=u+2 ∧ v.totient=u.totient+6 ∧ sg v=sg u+1 ∧ u%24=23 ∧
      (∃ t : ℕ, v=t^2) ∧
      (∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ 0< e ∧ (u=p^e ∨ v=p^e)) := by
  have C (n : ℕ) (H : n%3≠0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=> H (Nat.mod_eq_zero_of_dvd D)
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
    have B := Nat.mod_lt t (by decide : 0<3)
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
    have B := Nat.mod_lt q (by decide : 0<8)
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

private theorem gap_two_upper_sigma_one_lower_not_prime_power (p e v : ℕ) (hp : p.Prime)
    (he : 0< e) (N : v=p^e+2) (T : v.totient=(p^e).totient+6)
    (S : sg v=sg (p^e)+1) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  let u := p^(k+1)
  have NZ : (v:ℤ)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : (v.totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have SZ : (sg v:ℤ)=(sg u:ℤ)+1 := by exact_mod_cast S
  have H : productDefect v=productDefect u-2*(u:ℤ)-6*upperDefect u-(u.totient:ℤ)-2 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have P : productDefect u=(p:ℤ)^k := product_defect_prime_power p k hp
  have U : (p:ℤ)^k≤ upperDefect u := upper_prime_power_weight p k hp
  have NV := product_defect_nonneg v
  have P0 : 0≤(p:ℤ)^k := by positivity
  have U0 : 0≤(u:ℤ) := by positivity
  have T0 : 0≤(u.totient:ℤ) := by positivity
  linarith only [H,P,U,NV,P0,U0,T0]

private theorem twice_odd_exact_three_cores_force_upper_prime_square_power (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) :
    u%24=23 ∧ ∃ p k : ℕ, p.Prime ∧ p%4=3 ∧ 0< k ∧ v=p^(2*k) := by
  obtain ⟨N,T,S,R,⟨q,Q⟩,p,e,hp,P,E,H⟩ :=
    twice_odd_exact_three_cores_force_upper_square u v hu hv cU cV hN hPhi hSig
  refine ⟨R,?_⟩
  rcases H with L|U
  · exact (gap_two_upper_sigma_one_lower_not_prime_power p e v hp E (by simpa [L] using N)
      (by simpa [L] using T) (by simpa [L] using S)).elim
  · have F : v.factorization p=e := by simp [U,hp.factorization_pow]
    have K : v.factorization p=2*q.factorization p := by
      have q0 : q≠0 := by
        intro A
        subst q
        simp at Q
        omega
      rw [Q,Nat.factorization_pow]
      simp
    have X : e=2*q.factorization p := by omega
    exact ⟨p,q.factorization p,hp,P,by omega,U.trans (by rw [←X])⟩


-- GlobalDeficitTwiceOddThreeRepeat
private theorem gap_two_upper_power_prime_bound (u p k r : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hu : u%2=1) (po : p%2=1) (hr : r∈u.primeFactors)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6) : p+2≤ r := by
  have D := Nat.dvd_of_mem_primeFactors hr
  have Rodd : r%2=1 := by
    by_contra H
    have V : r%2=0 := by omega
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero V).trans D)
    omega
  have NE : r≠p := by
    rintro rfl
    have W : r∣u+2 := N ▸ dvd_pow_self r (by omega)
    have E := Nat.dvd_sub W D
    have W2 : r∣2 := by simpa using E
    have := Nat.le_of_dvd (by decide : 0<2) W2
    omega
  by_contra! R
  have R2 : (r:ℤ)+2≤ p := by exact_mod_cast (show r+2≤ p by omega)
  have PP : (5:ℤ)≤ p := by exact_mod_cast p5
  have A := lower_prime_power_weight p k hp
  have NZ : (p:ℤ)^(k+1)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : ((p^(k+1)).totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have L : lowerDefect u=(p:ℤ)^k+4 := by
    unfold lowerDefect at *
    push_cast at A
    omega
  have G := divisor_prime_times_lower_defect u r hr
  have M := mul_le_mul_of_nonneg_right (show (r:ℤ)≤(p:ℤ)-2 by omega) (lower_nonneg u)
  rw [L] at G M
  rw [pow_succ] at NZ
  have J : (p:ℤ)^2≤(p:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  nlinarith only [G,M,NZ,J,PP,sq_nonneg ((p:ℤ)-2)]

private theorem gap_two_upper_power_common_divisor (u p k d : ℕ) (hp : p.Prime)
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

private theorem gap_two_upper_power_repeated_prime_unique (u p k r : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hu : u%2=1) (po : p%2=1) (hr : r.Prime)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6)
    (D : r^2∣u) : r=2*p+1 ∧ ¬r^3∣u := by
  have R : r∣u := (dvd_pow_self r (by decide : (2:ℕ)≠0)).trans D
  have RF := Nat.mem_primeFactors.mpr ⟨hr,R,by omega⟩
  have L := gap_two_upper_power_prime_bound u p k r hp p5 hk hu po RF N T
  have W := Nat.totient_dvd_of_dvd D
  rw [Nat.totient_prime_pow_succ hr,pow_one] at W
  have Q : r∣u.totient := (dvd_mul_right r _).trans W
  have Y := gap_two_upper_power_common_divisor u p k r hp N T R Q
  have Y2 : r ∣ 2*p+1 := by
    rcases hr.dvd_mul.mp Y with A|A
    · have := Nat.le_of_dvd (by decide : 0<2) A
      omega
    · exact A
  have RR : r=2*p+1 := by
    obtain ⟨x,H⟩ := Y2
    have X : x=1 := by
      by_contra C
      have X0 : x≠0 := by rintro rfl; simp at H
      have XX := Nat.mul_le_mul_left r (show 2≤ x by omega)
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
  have V2 := Nat.le_of_dvd (by have := hr.pos; omega : 0<2*r) V
  have RP := Nat.mul_le_mul_left r (show 3≤ r by omega)
  nlinarith only [V2,RP,hr.pos]


-- GlobalDeficitProductThreePrimes
private theorem product_defect_prime_power_complement (r k t : ℕ) (hr : r.Prime)
    (hc : (r^(k+1)).Coprime t) :
    (r:ℤ)^k*(t:ℤ)^2 ≤ productDefect (r^(k+1)*t) := by
  let s := r^(k+1)
  have D : productDefect s=(r:ℤ)^k := product_defect_prime_power r k hr
  have B := product_defect_nonneg t
  change _≤ productDefect (s*t)
  unfold productDefect sg at B D ⊢
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc]
  push_cast
  let M : ℤ := (↑(ArithmeticFunction.sigma 1 s):ℤ)*s.totient
  have F := mul_nonneg (show 0≤ M by unfold M; positivity) B
  have K : M=(s:ℤ)^2-(r:ℤ)^k := by unfold M; linarith only [D]
  rw [show (↑(ArithmeticFunction.sigma 1 s):ℤ)*(↑(ArithmeticFunction.sigma 1 t))*
      ((s.totient:ℤ)*t.totient) =
      M*((↑(ArithmeticFunction.sigma 1 t):ℤ)*t.totient) by unfold M; ring]
  nlinarith only [F,congrArg (fun x : ℤ => x*(t:ℤ)^2) K]

private theorem product_defect_at_least_min_prime_times_of_three
    (n : ℕ) (H : 3≤ n.primeFactors.card) : (n.minFac:ℤ)*n≤ productDefect n := by
  have H1 : n≠1 := by rintro rfl; simp at H
  have H0 : n≠0 := by rintro rfl; simp at H
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime H1
  have R : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,Nat.minFac_dvd n,H0⟩
  obtain ⟨k,t,A,C,S⟩ := extract_specified_prime_power n r R
  have T0 : 0< t := by
    by_contra! L
    have X : t=0 := by omega
    rw [X,mul_zero] at A
    contradiction
  have htF : 2≤ t.primeFactors.card := by
    rw [S] at H
    have W := Finset.card_union_le ({r}:Finset ℕ) t.primeFactors
    simp at W H
    omega
  have L (p : ℕ) (hp : p∈t.primeFactors) : r≤ p := by
    have P := (Nat.prime_of_mem_primeFactors hp).two_le
    have T : p∣n := (Nat.dvd_of_mem_primeFactors hp).trans (A.symm ▸ dvd_mul_left t _)
    exact Nat.minFac_le_of_dvd P T
  have B : r^2≤ t := by
    calc
      _ ≤ r^t.primeFactors.card := Nat.pow_le_pow_right hr.pos htF
      _ = ∏ x ∈ t.primeFactors, r := by simp
      _ ≤ ∏ x ∈ t.primeFactors, x := by exact Finset.prod_le_prod' L
      _ ≤ t := Nat.le_of_dvd T0 (Nat.prod_primeFactors_dvd t)
  have Z : (r:ℤ)^2≤ t := by exact_mod_cast B
  have G := product_defect_prime_power_complement r k t hr C
  have W := mul_le_mul_of_nonneg_right Z (show 0≤(r:ℤ)^k*(t:ℤ) by positivity)
  change (r:ℤ)*n≤ _
  rw [A]
  push_cast
  rw [pow_succ]
  nlinarith only [G,W]

private theorem gap_two_upper_power_at_most_two_distinct (u p k : ℕ) (hp : p.Prime) (p5 : 5≤ p)
    (hk : 2≤ k) (hu : u%2=1) (po : p%2=1)
    (N : p^(k+1)=u+2) (T : (p^(k+1)).totient=u.totient+6)
    (S : sg (p^(k+1))=sg u+1) : u.primeFactors.card≤2 := by
  by_contra! L
  let v := p^(k+1)
  have H : 3≤ u.primeFactors.card := by omega
  have Low := product_defect_at_least_min_prime_times_of_three u H
  have u1 : 1< u := by
    have P := Nat.pow_le_pow_left p5 2
    have Q := Nat.pow_le_pow_right hp.pos (show 2≤ k+1 by omega)
    omega
  have R : u.minFac∈u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd u,by omega⟩
  have Q := gap_two_upper_power_prime_bound u p k u.minFac hp p5 hk hu po R N T
  have W := mul_le_mul_of_nonneg_right (show (7:ℤ)≤ u.minFac by exact_mod_cast (show 7≤ u.minFac by omega))
    (show 0≤(u:ℤ) by positivity)
  have NZ : (v:ℤ)=(u:ℤ)+2 := by exact_mod_cast N
  have TZ : (v.totient:ℤ)=(u.totient:ℤ)+6 := by exact_mod_cast T
  have SZ : (sg v:ℤ)=(sg u:ℤ)+1 := by exact_mod_cast S
  have EQ : productDefect u=productDefect v+2*(v:ℤ)+6*upperDefect v+(v.totient:ℤ)-2 := by
    unfold productDefect upperDefect
    rw [NZ,TZ,SZ]
    ring
  have PV : productDefect v=(p:ℤ)^k := product_defect_prime_power p k hp
  have PL : lowerDefect v=(p:ℤ)^k := lower_prime_power_weight p k hp
  have PU : 4*upperDefect v≤5*(p:ℤ)^k := upper_prime_power_at_most_five_fourths p k hp p5
  unfold lowerDefect at PL
  have P5Z : (5:ℤ)≤ p := by exact_mod_cast p5
  have VV : (v:ℤ)=(p:ℤ)*(p:ℤ)^k := by simp [v,pow_succ,mul_comm]
  have V25 : (25:ℤ)≤(p:ℤ)^k := by
    exact_mod_cast ((Nat.pow_le_pow_left p5 2).trans (Nat.pow_le_pow_right hp.pos hk))
  have J := mul_nonneg (show 0≤(p:ℤ)-5 by omega) (show 0≤(p:ℤ)^k by positivity)
  nlinarith only [Low,W,NZ,EQ,PV,PL,PU,VV,V25,J]


-- GlobalDeficitTwiceOddThreeClosed
private theorem gap_two_repeated_pair_defect_lt (p r s k : ℕ) (p7 : 7≤ p)
    (R : r=2*p+1) (N : p^(k+1)=r^2*s+2) (hk : 3≤ k) :
    (s:ℤ)+2*r+1 < (p:ℤ)^(k-1) := by
  let X : ℤ := (p:ℤ)^(k-1)
  have PP : (7:ℤ)≤ p := by exact_mod_cast p7
  have P2 : (p:ℤ)^2≤ X := pow_le_pow_right₀ (by omega) (by omega)
  have RZ : (r:ℤ)=2*(p:ℤ)+1 := by exact_mod_cast R
  have NZ : (p:ℤ)^2*X=(r:ℤ)^2*s+2 := by
    have H : (p:ℤ)^(k+1)=(r:ℤ)^2*s+2 := by exact_mod_cast N
    have E : k+1=2+(k-1) := by omega
    nth_rw 1 [E,pow_add] at H
    exact H
  have RS : 4*(p:ℤ)^2≤(r:ℤ)^2 := by
    rw [RZ]
    nlinarith only [PP]
  have B := mul_le_mul_of_nonneg_right RS (show 0≤(s:ℤ) by positivity)
  have Q : 4*(s:ℤ)≤ X := by
    apply le_of_mul_le_mul_left _ (show 0<(p:ℤ)^2 by positivity)
    nlinarith only [NZ,B]
  have I : 16*(p:ℤ)+12<3*(p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
  change (s:ℤ)+2*r+1< X
  linarith only [Q,P2,I,RZ]

private theorem gap_two_upper_even_power_impossible (u p j : ℕ) (hp : p.Prime) (p7 : 7≤ p)
    (po : p%2=1) (hj : 0< j) (hu : u%2=1)
    (N : p^(2*j)=u+2) (T : (p^(2*j)).totient=u.totient+6)
    (S : sg (p^(2*j))=sg u+1) : False := by
  obtain ⟨k,E⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*j≠0 by omega)
  rw [E] at N T S
  change p^(k+1)=u+2 at N
  change (p^(k+1)).totient=u.totient+6 at T
  change sg (p^(k+1))=sg u+1 at S
  have DZ : defect (p^(k+1))=defect u+3 := by unfold defect; omega
  have D0 := (small_defect_classification u).1
  have K : 3≤ k := by
    by_contra! L
    have H : k=1 := by omega
    subst k
    rw [defect_prime_pow p 1 hp] at DZ
    norm_num [Finset.sum_range_succ] at DZ
    omega
  have P : 0≤(p:ℤ) := by positivity
  have PP : (7:ℤ)≤ p := by exact_mod_cast p7
  have A : (p:ℤ)^(k-1)+p≤ defect (p^(k+1)) := by
    rw [defect_prime_pow p k hp]
    have Kp : k-1+1=k := by omega
    conv_rhs => rw [←Kp,Finset.sum_range_succ]
    have R : 1∈Finset.range (k-1) := Finset.mem_range.mpr (by omega)
    have G := Finset.single_le_sum (f:=fun i => (p:ℤ)^i) (fun i _ => pow_nonneg P i) R
    rw [pow_one] at G
    omega
  have X : (p:ℤ)^2≤(p:ℤ)^(k-1) := pow_le_pow_right₀ (by omega) (by omega)
  have P2 : (49:ℤ)≤(p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
  have C := gap_two_upper_power_at_most_two_distinct u p k hp (by omega) (by omega) hu po N T S
  have U1 : 1< u := by
    have G := Nat.pow_le_pow_right hp.pos (show 2≤ k+1 by omega)
    have B := Nat.pow_le_pow_left p7 2
    omega
  have C1 := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr U1)
  have PF := Nat.prod_primeFactors_pow_factorization (show u≠0 by omega)
  by_cases C2 : u.primeFactors.card=1
  · obtain ⟨r,H⟩ := Finset.card_eq_one.mp C2
    have R : r∈u.primeFactors := by simp [H]
    have Pr := Nat.prime_of_mem_primeFactors R
    have D := Pr.factorization_pos_of_dvd (by omega : u≠0) (Nat.dvd_of_mem_primeFactors R)
    rw [H,Finset.prod_singleton] at PF
    rw [PF] at N T S
    exact gap_two_upper_sigma_one_lower_not_prime_power r _ (p^(k+1)) Pr D N T S
  · obtain ⟨r,s,RS,F⟩ := Finset.card_eq_two.mp (show u.primeFactors.card=2 by omega)
    have R : r∈u.primeFactors := by simp [F]
    have J : s∈u.primeFactors := by simp [F]
    have Pr := Nat.prime_of_mem_primeFactors R
    have Ps := Nat.prime_of_mem_primeFactors J
    have Rpos := Pr.factorization_pos_of_dvd (by omega : u≠0) (Nat.dvd_of_mem_primeFactors R)
    have Spos := Ps.factorization_pos_of_dvd (by omega : u≠0) (Nat.dvd_of_mem_primeFactors J)
    let i := u.factorization r
    let l := u.factorization s
    rw [F,Finset.prod_insert (by simpa using RS),Finset.prod_singleton] at PF
    change u=r^i*s^l at PF
    have i2 : i≤2 := by
      by_contra! H
      have D : r^3∣u := by rw [PF]; exact (pow_dvd_pow r H).trans (dvd_mul_right _ _)
      have V := gap_two_upper_power_repeated_prime_unique u p k r hp (by omega) (by omega)
        hu po Pr N T ((pow_dvd_pow r (by decide : (2:ℕ)≤3)).trans D)
      exact V.2 D
    have l2 : l≤2 := by
      by_contra! H
      have D : s^3∣u := by rw [PF]; exact (pow_dvd_pow s H).trans (dvd_mul_left _ _)
      have V := gap_two_upper_power_repeated_prime_unique u p k s hp (by omega) (by omega)
        hu po Ps N T ((pow_dvd_pow s (by decide : (2:ℕ)≤3)).trans D)
      exact V.2 D
    have iPos : 0 < i := Rpos
    have lPos : 0 < l := Spos
    have OrI : i=1 ∨ i=2 := by omega
    have OrL : l=1 ∨ l=2 := by omega
    have rep (q : ℕ) (Pq : q.Prime) (D : q^2∣u) : q=2*p+1 :=
      (gap_two_upper_power_repeated_prime_unique u p k q hp (by omega) (by omega) hu po Pq N T D).1
    have exclude (q w : ℕ) (Hq : q.Prime) (Hw : w.Prime) (Hne : q≠w) (U : u=q^2*w) : False := by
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

private theorem twice_odd_exact_three_cores_impossible (u v : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (hN : 2*(3*v)=2*(3*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3*u))+12) : False := by
  obtain ⟨_,p,k,hp,P,K,V⟩ := twice_odd_exact_three_cores_force_upper_prime_square_power
    u v hu hv cU cV hN hPhi hSig
  obtain ⟨N,T,S,_,_,_⟩ := twice_odd_exact_three_cores_force_upper_square u v hu hv cU cV hN hPhi hSig
  have NP : p≠3 := by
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
    (hp : p.Prime) (he : 0< e) (H : v=p^e) (V : v%3≠0) (T : v.totient%3=0) :
    v%3=1 := by
  have P : p%3≠0 := by
    intro P0
    rw [H,Nat.pow_mod,P0,zero_pow (by omega : e≠0)] at V
    exact V rfl
  have F : p^(e-1)%3≠0 := by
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

private theorem twice_odd_deep_lower_three_forces_power (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (u2 : 2< u) (v2 : 2< v) (hk : 0< k)
    (hN : 2*(3*v)=2*(3^(k+1)*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3^(k+1)*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3^(k+1)*u))+12) :
    v=3^k*u+2 ∧ v.totient=3^k*u.totient+6 ∧
      4*sg v=sg (3^(k+1))*sg u+4 ∧
      (∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ p≠3 ∧ 0< e ∧ u=p^e) := by
  have C (n : ℕ) (H : n%3≠0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=> H (Nat.mod_eq_zero_of_dvd D)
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
    have Pn : p≠3 := by
      rintro rfl
      exact cU (Nat.mod_eq_zero_of_dvd (J ▸ dvd_pow_self 3 (by omega)))
    exact ⟨p,e,P,Q,Pn,H,J⟩
  · obtain ⟨p,e,P,_,H,J⟩ := odd_totient_two_exact_prime_power v hv R
    have Y := prime_power_one_mod_three_of_phi v p e P H J cV T3
    omega


-- GlobalDeficitTwiceOddThreeDeepLowerClosed
private theorem sigma_three_power_lower (k : ℕ) (hk : 0< k) :
    13*(3:ℕ)^k ≤ 3*sg (3^(k+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  unfold sg
  change 13*3^(j+1) ≤ 3*ArithmeticFunction.sigma 1 (3^(j+1+1))
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  rw [pow_succ (3:ℕ) (j+1),pow_succ (3:ℕ) j]
  omega

private theorem gap_ternary_scaled_lower_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (p7 : 7≤ p) (he : 0< e) (hk : 0< k) (hu : 2< u) (H : u=p^e)
    (N : v=3^k*u+2) (T : v.totient=3^k*u.totient+6)
    (S : 4*sg v=sg (3^(k+1))*sg u+4) : False := by
  obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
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
  have AS : 13*B≤3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have SU0 : 0≤ SU := by dsimp [SU]; positivity
  have TU0 : 0≤ TU := by dsimp [TU]; positivity
  have TV0 : 0≤ TV := by dsimp [TV]; positivity
  have B0 : 0≤ B := by dsimp [B]; positivity
  have X1 : 1≤ X := by
    dsimp [X]
    exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have PP : (7:ℤ)≤ p := by exact_mod_cast p7
  have PU : U=(p:ℤ)*X := by
    dsimp [U,X]
    rw [H]
    push_cast
    rw [Nat.succ_eq_add_one,pow_succ']
  have U2 : 13*X≤ U^2 := by
    have H13 : 13≤(p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
    rw [PU]
    have K := mul_le_mul_of_nonneg_right H13 (show 0≤ X by omega)
    have J := mul_le_mul_of_nonneg_left (show 1≤ X by omega) (show 0≤(p:ℤ)^2*X by positivity)
    nlinarith only [K,J]
  have Q : productDefect u=X := by rw [H]; exact product_defect_prime_power p j hp
  have QZ : SU*TU=U^2-X := by unfold productDefect at Q; change U^2-SU*TU=X at Q; omega
  have F : 12*U^2 ≤ 13*SU*TU := by nlinarith only [U2,QZ]
  have V1 : 13*B*SU+12≤12*SV := by
    have M := mul_le_mul_of_nonneg_right AS SU0
    nlinarith only [SZ,M]
  have Prod := mul_le_mul_of_nonneg_right V1 TV0
  rw [TZ] at Prod
  have W := mul_le_mul_of_nonneg_right F (sq_nonneg B)
  have E1 : U≤ SU := by
    have q := (upper_pos u (by omega)).le
    unfold upperDefect at q
    exact sub_nonneg.mp q
  have J := mul_le_mul_of_nonneg_left E1 B0
  have TN : 0≤ B*TU := mul_nonneg B0 TU0
  have UN : 0≤ B*U := mul_nonneg B0 (by dsimp [U]; positivity)
  have VQ := product_defect_nonneg v
  unfold productDefect at VQ
  change 0≤(v:ℤ)^2-SV*TV at VQ
  rw [NZ,TZ] at VQ
  nlinarith only [Prod,W,J,TN,UN,VQ]

private theorem twice_odd_deep_lower_three_impossible (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0) (hk : 0< k)
    (hN : 2*(3*v)=2*(3^(k+1)*u)+12)
    (hPhi : (2*(3*v)).totient=(2*(3^(k+1)*u)).totient+12)
    (hSig : sg (2*(3*v))=sg (2*(3^(k+1)*u))+12) : False := by
  have u2 : 2< u := by
    by_contra! L
    have U : u=1 := by omega
    rw [U,mul_one] at hN hPhi hSig
    have O : 3^(k+1)%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
    exact twice_odd_lower_core_not_prime_power (3*v) 3 k (by decide) O (by omega) hN hPhi hSig
  have v2 : 2< v := by
    have K : 0<3^(k+1) := by positivity
    have M := Nat.mul_pos K (show 0< u by omega)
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
    (hp : p.Prime) (he : 0< e) (H : v=p^e) (V : v%3≠0) (T : v.totient%3=0) :
    p%3=1 := by
  have P : p%3≠0 := by
    intro P0
    rw [H,Nat.pow_mod,P0,zero_pow (by omega : e≠0)] at V
    exact V rfl
  have F : p^(e-1)%3≠0 := by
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

private theorem twice_odd_deep_upper_three_power_split (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (hk : 0< k)
    (hN : 2*(3^(k+1)*u)=2*(3*v)+12)
    (hPhi : (2*(3^(k+1)*u)).totient=(2*(3*v)).totient+12)
    (hSig : sg (2*(3^(k+1)*u))=sg (2*(3*v))+12) :
    3^k*u=v+2 ∧ 3^k*u.totient=v.totient+6 ∧
      sg (3^(k+1))*sg u=4*sg v+4 ∧
      ((∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ p≠3 ∧ 0< e ∧ u=p^e) ∨
       (∃ p e : ℕ, p.Prime ∧ p%12=7 ∧ 0< e ∧ v=p^e)) := by
  have C (n : ℕ) (H : n%3≠0) : (3:ℕ).Coprime n := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun D=> H (Nat.mod_eq_zero_of_dvd D)
  have CX := (C u cU).pow_left (k+1)
  have Vodd : (3*v)%2=1 := by omega
  have O : 3^k%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
  have Uodd : (3^(k+1)*u)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod (3:ℕ),show 3%2=1 by decide,one_pow,hu]
    decide
  have u2 : 2< u := by
    by_contra! L
    have U : u=1 := by omega
    rw [U,mul_one] at hN hPhi hSig
    have PO : 3^(k+1)%2=1 := by simpa [U] using Uodd
    exact twice_odd_upper_core_not_prime_power (3*v) 3 (k+1) (by decide) (by omega)
      Vodd PO hN hPhi hSig
  obtain ⟨N,T,S⟩ := twice_odd_exact_core_shifts _ _ Vodd Uodd hN hPhi hSig
  have N0 : 3^k*u=v+2 := by rw [pow_succ'] at N; nlinarith only [N]
  have v2 : 2< v := by
    have A := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤ k by omega)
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
    have Pn : p≠3 := by
      rintro rfl
      exact cU (Nat.mod_eq_zero_of_dvd (J ▸ dvd_pow_self 3 (by omega)))
    exact Or.inl ⟨p,e,P,Q,Pn,H,J⟩
  · obtain ⟨p,e,P,Q,H,J⟩ := odd_totient_two_exact_prime_power v hv R
    have Y := phi_power_mod_three_forces_base v p e P H J cV T3
    exact Or.inr ⟨p,e,P,by omega,H,J⟩


-- GlobalDeficitTwiceOddThreeDeepUpperShallowPowerClosed
private theorem ternary_upper_deep_shallow_power_bound (u v p j k : ℕ)
    (hp : p.Prime) (p5 : 5≤ p) (hk : 0< k) (H : v=p^(j+1))
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) :
    ((p:ℤ)-2)*(p:ℤ)^j≤38 := by
  let B : ℤ := (3:ℤ)^k
  let X : ℤ := (p:ℤ)^j
  let A : ℤ := (sg (3^(k+1)):ℤ)
  have BV : (v:ℤ)=(p:ℤ)*X := by simp [H,X,pow_succ,mul_comm]
  have NZ : B*u=(v:ℤ)+2 := by dsimp [B]; exact_mod_cast N
  have TZ : B*u.totient=(v.totient:ℤ)+6 := by dsimp [B]; exact_mod_cast T
  have SZ : A*sg u=4*(sg v:ℤ)+4 := by dsimp [A]; exact_mod_cast S
  have AS : 13*B≤3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have G := mul_le_mul_of_nonneg_right AS (show 0≤(sg u:ℤ) by positivity)
  have UV : 4*upperDefect v≤5*X := by
    rw [H]
    exact upper_prime_power_at_most_five_fourths p j hp p5
  have LV : lowerDefect v=X := by rw [H]; exact lower_prime_power_weight p j hp
  have D := (small_defect_classification u).1
  unfold upperDefect at UV
  unfold lowerDefect at LV
  unfold defect at D
  have M := mul_nonneg (show 0≤ B by dsimp [B]; positivity) D
  change _≤38
  nlinarith only [BV,NZ,TZ,SZ,G,UV,LV,M]

private theorem tiny_ternary_cases (u v k : ℕ)
    (hk : 0< k) (vShape : v=7 ∨ v=19 ∨ v=31 ∨ v=49) (cu : u%3≠0)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  have K : k<4 := by
    by_contra! L
    have Q := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) L
    have H := Nat.mul_le_mul_left (3^k) (show 1≤ u by omega)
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

private theorem ternary_upper_deep_shallow_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (P : p%12=7) (he : 0< e) (hk : 0< k) (cu : u%3≠0) (H : v=p^e)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  rw [E] at H
  have P7 : 7≤ p := by omega
  have B := ternary_upper_deep_shallow_power_bound u v p j k hp (by omega) hk H N T S
  have p7 : (7:ℤ)≤ p := by exact_mod_cast P7
  have X1 : 1≤(p:ℤ)^j := one_le_pow₀ (by omega)
  have X : (p:ℤ)-2≤38 := by
    have M := mul_nonneg (show 0≤(p:ℤ)-2 by omega) (show 0≤(p:ℤ)^j-1 by omega)
    nlinarith only [M,B]
  have J : j≤1 := by
    by_contra! L
    have Q : (p:ℤ)^2≤(p:ℤ)^j := pow_le_pow_right₀ (by omega) L
    have F : (49:ℤ)≤(p:ℤ)^2 := by nlinarith only [p7,sq_nonneg ((p:ℤ)-7)]
    have M := mul_le_mul_of_nonneg_right (show (5:ℤ)≤(p:ℤ)-2 by omega) (show 0≤(p:ℤ)^j by positivity)
    nlinarith only [M,B,Q,F]
  have Z : v=7 ∨ v=19 ∨ v=31 ∨ v=49 := by
    have j01 : j=0 ∨ j=1 := by omega
    rcases j01 with rfl|rfl
    · simp only [Nat.succ_eq_add_one,zero_add,pow_one] at H
      omega
    · rw [pow_one] at B
      have G : p=7 := by
        by_contra H
        have K : (19:ℤ)≤ p := by exact_mod_cast (show 19≤ p by omega)
        nlinarith only [B,K,sq_nonneg ((p:ℤ)-19)]
      subst p
      simp at H
      omega
  exact tiny_ternary_cases u v k hk Z cu N T S


-- GlobalDeficitTwiceOddThreeDeepUpperBothClosed
private theorem ternary_upper_deep_power_small (u v p j k : ℕ)
    (hp : p.Prime) (p7 : 7≤ p) (hk : 0< k) (H : u=p^(j+1))
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : 3^k*u<75 := by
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
  have AS : 13*B≤3*A := by dsimp [B,A]; exact_mod_cast sigma_three_power_lower k hk
  have SU0 : 0≤ SU := by dsimp [SU]; positivity
  have TV0 : 0≤ TV := by dsimp [TV]; positivity
  have B0 : 0≤ B := by dsimp [B]; positivity
  have X1 : 1≤ X := by dsimp [X]; exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have PP : (7:ℤ)≤ p := by exact_mod_cast p7
  have PU : U=(p:ℤ)*X := by
    dsimp [U,X]
    rw [H]
    push_cast
    rw [pow_succ']
  have U7 : 7*X≤ U := by rw [PU]; exact mul_le_mul_of_nonneg_right PP (by omega)
  have U2 : 49*X≤ U^2 := by
    have H49 : 49≤(p:ℤ)^2 := by nlinarith only [PP,sq_nonneg ((p:ℤ)-7)]
    rw [PU]
    have K := mul_le_mul_of_nonneg_right H49 (show 0≤ X by omega)
    have J := mul_le_mul_of_nonneg_left X1 (show 0≤(p:ℤ)^2*X by positivity)
    nlinarith only [K,J]
  have Q : productDefect u=X := by rw [H]; exact product_defect_prime_power p j hp
  have QZ : SU*TU=U^2-X := by unfold productDefect at Q; change U^2-SU*TU=X at Q; omega
  have L : lowerDefect u=X := by rw [H]; exact lower_prime_power_weight p j hp
  change U-TU=X at L
  have C : 4*upperDefect u≤5*X := by
    rw [H]
    exact upper_prime_power_at_most_five_fourths p j hp (by omega)
  change 4*(SU-U)≤5*X at C
  have V1 : 13*B*SU-12≤12*SV := by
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
  change 0≤(v:ℤ)^2-SV*TV at VQ
  rw [NZ,TZ] at VQ
  have XB : 0≤ B*X := mul_nonneg B0 (by omega)
  by_contra! h
  have W75 : 75≤ Z := by dsimp [Z,B,U]; exact_mod_cast h
  have Pos : 0<36*Z^2-2660*Z+1176 := by
    have M := mul_nonneg (show 0≤ Z-75 by omega) (show 0≤36*Z-2660 by omega)
    nlinarith only [M,W75]
  dsimp only [Z] at VQ Pos
  nlinarith only [Prod, F, W, J, QQ, LL, VQ, XB, Pos]

private theorem ternary_upper_deep_power_impossible (u v p e k : ℕ)
    (hp : p.Prime) (P : p%4=3) (pn : p≠3) (he : 0< e) (hk : 0< k) (H : u=p^e)
    (N : 3^k*u=v+2) (T : 3^k*u.totient=v.totient+6)
    (S : sg (3^(k+1))*sg u=4*sg v+4) : False := by
  have p7 : 7≤ p := by have := hp.two_le; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  have K := ternary_upper_deep_power_small u v p j k hp p7 hk H N T S
  have B : 3≤(3:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤ k by omega)
  have u7 : 7≤ u := by
    rw [H]
    exact p7.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1≤ j+1 by omega))
  have J : j=0 := by
    by_contra h
    have M := Nat.pow_le_pow_right hp.pos (show 2≤ j+1 by omega)
    rw [←H] at M
    nlinarith [Nat.mul_le_mul B u7, Nat.mul_le_mul B (show 49≤ u by nlinarith)]
  subst j
  simp at H
  subst u
  have k2 : k≤2 := by
    by_contra! h
    have M := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤ k by omega)
    exact (by omega : ¬27*p≤3^k*p) (Nat.mul_le_mul_right p M)
  have p24 : p<25 := by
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

private theorem twice_odd_deep_upper_three_impossible (u v k : ℕ)
    (hu : u%2=1) (hv : v%2=1) (cU : u%3≠0) (cV : v%3≠0)
    (hk : 0< k)
    (hN : 2*(3^(k+1)*u)=2*(3*v)+12)
    (hPhi : (2*(3^(k+1)*u)).totient=(2*(3*v)).totient+12)
    (hSig : sg (2*(3^(k+1)*u))=sg (2*(3*v))+12) : False := by
  obtain ⟨N,T,S,⟨p,e,P,Q,R,E,H⟩|⟨p,e,P,Q,E,H⟩⟩ :=
    twice_odd_deep_upper_three_power_split u v k hu hv cU cV hk hN hPhi hSig
  · exact ternary_upper_deep_power_impossible u v p e k P Q R E hk H N T S
  · exact ternary_upper_deep_shallow_power_impossible u v p e k P Q E hk cU H N T S


-- GlobalDeficitTwiceOddThreeAllClosed
private theorem three_exact_unitary (n : ℕ) (hn : n≠0) (D : 3∣n) :
    ∃ k t : ℕ, n=3^(k+1)*t ∧ t%3≠0 := by
  have P : Nat.Prime 3 := by decide
  obtain ⟨t,E,C⟩ := full_prime_power_unitary n 3 hn P
  have F := P.factorization_pos_of_dvd hn D
  obtain ⟨k,K⟩ := Nat.exists_eq_succ_of_ne_zero (show n.factorization 3≠0 by omega)
  rw [K] at C E
  refine ⟨k,t,E,?_⟩
  rw [Nat.coprime_pow_left_iff (by omega : 0< k+1),Nat.Prime.coprime_iff_not_dvd P] at C
  exact fun H=> C (Nat.dvd_of_mod_eq_zero H)

private theorem twice_odd_multiple_three_impossible (a b : ℕ)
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

private theorem sigma_pp_mul (p k a : ℕ) (hp : p.Prime) (ha : ¬p∣a) (hk : k≠0) :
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

private theorem sig_three_zero_of_self_two (n : ℕ) (N : n%3=2) : sg n%3=0 := by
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
        · rw [Nat.pow_mod p,F,zero_pow (by omega : k≠0)] at R
          norm_num at R
        · rw [Nat.pow_mod p,F,one_pow] at R
          norm_num at R
      have K : k%2=1 := by
        by_contra C
        have W := pow_mod_three_even p k P (by omega)
        omega
      rw [Nat.mul_mod, sigma_pp_mod_three_of_two p k hp P K, zero_mul,Nat.zero_mod]

private theorem sigma_mod_three_zero_of_phi_nonzero_and_even (n : ℕ)
    (N : n%3≠0) (O : n%2=1) (T : n.totient%3≠0) (S : sg n%2=0) :
    sg n%3=0 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have H : sg 1=1 := by decide
    omega
  | prime_pow_mul a p k hp ha hk ih =>
    have C : (p^k).Coprime a :=
      (Nat.coprime_pow_left_iff (by omega : 0 < k) p a).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 ha)
    have am (m : ℕ) (H : (p^k*a)%m≠0) : a%m≠0 := by
      intro A
      rw [Nat.mul_mod,A,mul_zero,Nat.zero_mod] at H
      exact H rfl
    have pm (m : ℕ) (H : (p^k*a)%m≠0) : p%m≠0 := by
      intro A
      rw [Nat.mul_mod,Nat.pow_mod p,A,zero_pow (by omega : k≠0),Nat.zero_mod,zero_mul,Nat.zero_mod] at H
      exact H rfl
    have a3 := am 3 N
    have a2 : a%2=1 := by have := am 2 (by omega); omega
    have p2 : p%2=1 := by have := pm 2 (by omega); omega
    have p3 := pm 3 N
    rw [Nat.totient_mul C] at T
    have AT : a.totient%3≠0 := by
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

private theorem twice_odd_cores_one_mod_three_and_phi_zero (a b : ℕ)
    (ha : a%2=1) (hb : b%2=1)
    (N : 2*b=2*a+12)
    (T : (2*b).totient=(2*a).totient+12)
    (S : sg (2*b)=sg (2*a)+12) :
    a%3=1 ∧ b%3=1 ∧ a.totient%3=0 ∧ b.totient%3=0 := by
  obtain ⟨DN,DT,DS⟩ := twice_odd_exact_core_shifts a b ha hb N T S
  obtain ⟨EA,EB⟩ := twice_odd_core_sigma_even a b ha hb N T S
  have A0 : a%3≠0 := by
    intro H
    exact twice_odd_multiple_three_impossible a b ha hb (Nat.dvd_of_mod_eq_zero H) N T S
  have A2 : a%3≠2 := by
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


-- GlobalDeficitTwiceOddPowerImbalance
private theorem product_defect_mul_coprime (a b : ℕ) (C : a.Coprime b) :
    productDefect (a*b)=(a:ℤ)^2*productDefect b+(b:ℤ)^2*productDefect a-
      productDefect a*productDefect b := by
  unfold productDefect sg
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C,Nat.totient_mul C]
  push_cast
  ring

private theorem two_power_scaled_product_defect (p q i j : ℕ) (P : p.Prime) (Q : q.Prime) (PQ : p≠q)
    (I : 0 < i) (J : 0 < j) :
    (p:ℤ)*q*productDefect (p^i*q^j)=((p^i*q^j:ℕ):ℤ)*((p:ℤ)^(i+1)+(q:ℤ)^(j+1)-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have C : (p^(k+1)).Coprime (q^(l+1)) := ((Nat.coprime_primes P Q).mpr PQ).pow_left _ |>.pow_right _
  rw [product_defect_mul_coprime _ _ C,product_defect_prime_power p k P,product_defect_prime_power q l Q]
  push_cast
  simp only [Nat.succ_eq_add_one,pow_succ]
  ring


-- OddPureDefect1330
private theorem equal_jump_defects1330 (a b h : ℕ) (N : b=a+h)
    (T : b.totient=a.totient+h) (S : sg b=sg a+h) :
    lowerDefect b=lowerDefect a ∧ defect b=defect a ∧
      productDefect b=productDefect a-(h:ℤ)*defect a := by
  have NZ : (b:ℤ)=(a:ℤ)+h := by exact_mod_cast N
  have TZ : (b.totient:ℤ)=(a.totient:ℤ)+h := by exact_mod_cast T
  have SZ : (sg b:ℤ)=(sg a:ℤ)+h := by exact_mod_cast S
  unfold lowerDefect defect productDefect
  rw [NZ,TZ,SZ]
  exact ⟨by ring,by ring,by ring⟩


-- OddBalanceMoments1430
private def signedOddJump1430 (x y : ℕ) : Prop :=
  (y=x+12 ∧ y.totient=x.totient+12 ∧ sg y=sg x+12) ∨
  (x=y+12 ∧ x.totient=y.totient+12 ∧ sg x=sg y+12)


-- SingletonWeight1430
private def singles1430 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p=> n.factorization p=1)

private theorem singleton_product_defect_lower1430 (n r : ℕ) (R : r∈singles1430 n) :
    (n:ℤ)^2≤(r:ℤ)^2*productDefect n := by
  obtain ⟨RF,F⟩:=Finset.mem_filter.mp R
  have P := Nat.prime_of_mem_primeFactors RF
  have N0 := (Nat.mem_primeFactors.mp RF).2.2
  obtain ⟨k,t,A,C,_⟩:=extract_specified_prime_power n r RF
  have H : k+1≤ n.factorization r := (P.pow_dvd_iff_le_factorization N0).mp
    (by rw [A]; exact dvd_mul_right _ _)
  have K : k=0 := by omega
  subst k
  have V := product_defect_prime_power_complement r 0 t P C
  simp only [pow_zero,one_mul] at V
  have J := mul_le_mul_of_nonneg_left V (sq_nonneg (r:ℤ))
  rw [A]
  push_cast
  norm_num [pow_one]
  simpa only [zero_add,pow_one,mul_pow] using J


-- AllPowerMoments1530
private theorem sigma_geometric_ratio1530 (p i k : ℕ) (PP : p.Prime) (K : k+1≤ p) :
    (k:ℤ)*sg (p^i)≤((k:ℤ)+1)*((p:ℤ)^i) := by
  let G : ℤ := sg (p^i)
  let B : ℤ := (p:ℤ)^i
  have E := sigma_prime_power_geometric_exact p i PP
  have E' : ((p:ℤ)-1)*G+1=(p:ℤ)*B := by
    have R:=congrArg (fun z : ℕ=>(z:ℤ)) E
    push_cast [Nat.cast_sub PP.one_lt.le,pow_succ'] at R
    exact R
  have N : 0≤ G-B := by simpa [G,B,upperDefect] using upper_nonneg (p^i)
  have V:=mul_le_mul_of_nonneg_right (show (k:ℤ)≤(p:ℤ)-1 by omega) N
  nlinarith only [V,E']

private theorem all_two_power_upper_defect1530 (x p q i j : ℕ)
    (PP : p.Prime) (QP : q.Prime) (PQ : p≠q) (P : 3≤ p) (Q : 5≤ q)
    (A : x=p^i*q^j) :
    8*upperDefect x≤7*(x:ℤ) := by
  have C : (p^i).Coprime (q^j) := (((Nat.coprime_primes PP QP).mpr PQ).pow_left i).pow_right j
  have S : sg x=sg (p^i)*sg (q^j) := by
    rw [A]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  have E:=mul_le_mul (sigma_geometric_ratio1530 p i 2 PP (by omega))
    (sigma_geometric_ratio1530 q j 4 QP (by omega)) (by positivity) (by positivity)
  have E' : 8*(sg x:ℤ)≤15*(x:ℤ) := by
    rw [S,A]
    push_cast
    norm_num at E
    nlinarith only [E]
  unfold upperDefect
  linarith only [E']


-- SharedThreePower1530
private theorem shared_three_is_singleton1530 (x y : ℕ) (Y0 : y≠0) (X9 : 9∣x)
    (H : y=x+12 ∨ x=y+12) : 3∈singles1430 y := by
  have P : Nat.Prime 3 := Nat.prime_three
  have X3 : 3∣x := (by decide : (3:ℕ)∣9).trans X9
  have Y3 : 3∣y := by rcases H with L|L <;> omega
  have Y9 : ¬9∣y := by
    intro D
    rcases H with L|L <;> omega
  have F : 1≤ y.factorization 3 := P.factorization_pos_of_dvd Y0 Y3
  have G : ¬2≤ y.factorization 3 := by
    intro T
    exact Y9 ((P.pow_dvd_iff_le_factorization Y0).mpr T)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨P,Y3,Y0⟩,by omega⟩

private theorem large_components_product_defect_twentieth1530 (x p q i j : ℕ)
    (PP : p.Prime) (QP : q.Prime) (PQ : p≠q)
    (I : 1≤ i) (J : 1≤ j) (A : x=p^i*q^j)
    (P27 : 27≤ p^(i+1)) (Q125 : 125≤ q^(j+1)) :
    20*productDefect x≤(x:ℤ)^2 := by
  let F : ℤ := (p:ℤ)^(i+1)
  let G : ℤ := (q:ℤ)^(j+1)
  have FL : 27≤ F := by dsimp [F]; exact_mod_cast P27
  have GLow : 125≤ G := by dsimp [G]; exact_mod_cast Q125
  have XF : (p:ℤ)*q*(x:ℤ)=F*G := by
    rw [A]
    unfold F G
    push_cast
    rw [pow_succ (p:ℤ),pow_succ (q:ℤ)]
    ring
  have XD : (p:ℤ)*q*productDefect x=(x:ℤ)*(F+G-1) := by
    rw [A]
    exact two_power_scaled_product_defect p q i j PP QP PQ I J
  have C : 20*(F+G-1)≤ F*G := by
    have V:=mul_le_mul (show 7≤ F-20 by omega) (show 105≤ G-20 by omega)
      (by decide : (0:ℤ)≤105) (show 0≤ F-20 by omega)
    nlinarith only [V]
  have XP : (0:ℤ)≤ x := by positivity
  apply (mul_le_mul_iff_left₀ (show (0:ℤ)<(p:ℤ)*q by
    exact mul_pos (by exact_mod_cast PP.pos) (by exact_mod_cast QP.pos))).mp
  have T:=mul_le_mul_of_nonneg_right C XP
  nlinarith only [T,congrArg (fun z : ℤ=>20*z) XD,congrArg (fun z : ℤ=>(x:ℤ)*z) XF]

private theorem odd_two_base_three_by_moments1530 (x y q i j : ℕ)
    (QP : q.Prime) (Q : 5≤ q) (I : 2≤ i) (J : 1≤ j)
    (A : x=3^i*q^j) (Xmin : 210≤ x) (Q125 : 125≤ q^(j+1))
    (H : signedOddJump1430 x y) : False := by
  have P := Nat.prime_three
  have PQ : (3:ℕ)≠q := by omega
  have P27 : 27≤ (3:ℕ)^(i+1) :=
    (by decide : 27≤(3:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have DQ := large_components_product_defect_twentieth1530 x 3 q i j P QP PQ (by omega) J A P27 Q125
  have SP := all_two_power_upper_defect1530 x 3 q i j P QP PQ (by decide) Q A
  have Lx : (x:ℤ)≤3*lowerDefect x := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have E : (3:ℤ)*q*lowerDefect x=((3:ℤ)+q-1)*(x:ℤ) := by
      obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
      rw [A]
      have C : ((3:ℕ)^(t+1)).Coprime (q^(k+1)) :=
        (((Nat.coprime_primes P QP).mpr PQ).pow_left _).pow_right _
      unfold lowerDefect
      rw [Nat.totient_mul C,Nat.totient_prime_pow_succ P,Nat.totient_prime_pow_succ QP]
      push_cast [Nat.cast_sub QP.one_lt.le]
      rw [pow_succ (3:ℤ),pow_succ (q:ℤ)]
      ring
    apply (mul_le_mul_iff_left₀ (show (0:ℤ)< q by exact_mod_cast QP.pos)).mp
    have V := mul_nonneg (by decide : (0:ℤ)≤2) (show (0:ℤ)≤ x by positivity)
    nlinarith only [E,V]
  have D : 12*defect x≤7*(x:ℤ) := by
    unfold defect
    unfold upperDefect lowerDefect at *
    have Xp : (0:ℤ)≤ x := by positivity
    linarith only [Lx,SP,Xp]
  have Qg : productDefect y≤ productDefect x+7*(x:ℤ) := by
    rcases H with ⟨N,T,S⟩|⟨N,T,S⟩
    · have R := (equal_jump_defects1330 x y 12 N T S).2.2
      change productDefect y=productDefect x-(12:ℤ)*defect x at R
      have W : 0≤ defect x := (small_defect_classification x).1
      have Xp : (0:ℤ)≤ x := by positivity
      linarith only [R,W,Xp]
    · obtain ⟨_,E,R⟩:=equal_jump_defects1330 y x 12 N T S
      rw [←E] at R
      change productDefect x=productDefect y-(12:ℤ)*defect x at R
      linarith only [R,D]
  have NX : 9∣x := by
    rw [A]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 I) _
  have N : y=x+12 ∨ x=y+12 := H.imp And.left And.left
  have Xp : (0:ℤ)< x := by omega
  have XY : 9*(x:ℤ)≤10*(y:ℤ) := by rcases N with N|N <;> omega
  have Y0 : y≠0 := by omega
  have S3 := singleton_product_defect_lower1430 y 3 (shared_three_is_singleton1530 x y Y0 NX N)
  have S3' : (y:ℤ)^2≤9*productDefect y := by norm_num at S3; exact S3
  have B : 210*(x:ℤ)≤(x:ℤ)^2 := by
    have F := mul_le_mul_of_nonneg_right (show (210:ℤ)≤ x by exact_mod_cast Xmin) Xp.le
    nlinarith only [F]
  have A : 12*productDefect y≤(x:ℤ)^2 := by linarith only [DQ,Qg,B]
  have Z:=pow_le_pow_left₀ (show (0:ℤ)≤9*(x:ℤ) by positivity) XY 2
  nlinarith only [S3',A,Z,sq_pos_of_pos Xp]

private theorem odd_no_two_repeated_with_three1530 (x y q i j : ℕ)
    (QP : q.Prime) (Q : 5≤ q) (I : 2≤ i) (J : 2≤ j)
    (A : x=3^i*q^j) (H : signedOddJump1430 x y) : False := by
  have Xb : 210≤ x := by
    rw [A]
    exact (by decide : 210≤(3:ℕ)^2*5^2).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) I)
        ((Nat.pow_le_pow_left Q 2).trans (Nat.pow_le_pow_right QP.pos J)))
  have Qb : 125≤ q^(j+1) :=
    (Nat.pow_le_pow_left Q 3).trans (Nat.pow_le_pow_right QP.pos (by omega))
  exact odd_two_base_three_by_moments1530 x y q i j QP Q I (by omega) A Xb Qb H


-- OddThreeSweep1530
private theorem general_twentieth_product_defect1530 (x p q i j : ℕ)
    (PP : p.Prime) (QP : q.Prime) (PQ : p≠q)
    (I : 1≤ i) (J : 1≤ j) (A : x=p^i*q^j)
    (B : 20*((p:ℤ)^(i+1)+(q:ℤ)^(j+1)-1)≤(p:ℤ)^(i+1)*(q:ℤ)^(j+1)) :
    20*productDefect x≤(x:ℤ)^2 := by
  let F : ℤ := (p:ℤ)^(i+1)
  let G : ℤ := (q:ℤ)^(j+1)
  have XF : (p:ℤ)*q*(x:ℤ)=F*G := by
    rw [A]
    unfold F G
    push_cast
    rw [pow_succ (p:ℤ),pow_succ (q:ℤ)]
    ring
  have XD : (p:ℤ)*q*productDefect x=(x:ℤ)*(F+G-1) := by
    rw [A]
    exact two_power_scaled_product_defect p q i j PP QP PQ I J
  have XP : (0:ℤ)≤ x := by positivity
  apply (mul_le_mul_iff_left₀ (show (0:ℤ)<(p:ℤ)*q by
    exact mul_pos (by exact_mod_cast PP.pos) (by exact_mod_cast QP.pos))).mp
  have T:=mul_le_mul_of_nonneg_right B XP
  change 20*(F+G-1)*(x:ℤ)≤ F*G*(x:ℤ) at T
  nlinarith only [T,congrArg (fun z : ℤ=>20*z) XD,congrArg (fun z : ℤ=>(x:ℤ)*z) XF]

private theorem three_power_lower_large1530 (x q i j : ℕ) (QP : q.Prime) (Q : 5≤ q)
    (I : 1≤ i) (J : 1≤ j) (A : x=3^i*q^j) :
    (x:ℤ)≤3*lowerDefect x := by
  have P := Nat.prime_three
  have PQ : (3:ℕ)≠q := by omega
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have E : (3:ℤ)*q*lowerDefect x=((3:ℤ)+q-1)*(x:ℤ) := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [A]
    have C : ((3:ℕ)^(t+1)).Coprime (q^(k+1)) :=
      (((Nat.coprime_primes P QP).mpr PQ).pow_left _).pow_right _
    unfold lowerDefect
    rw [Nat.totient_mul C,Nat.totient_prime_pow_succ P,Nat.totient_prime_pow_succ QP]
    push_cast [Nat.cast_sub QP.one_lt.le]
    rw [pow_succ (3:ℤ),pow_succ (q:ℤ)]
    ring
  apply (mul_le_mul_iff_left₀ (show (0:ℤ)< q by exact_mod_cast QP.pos)).mp
  have V := mul_nonneg (by decide : (0:ℤ)≤2) (show (0:ℤ)≤ x by positivity)
  nlinarith only [E,V]

private theorem three_power_sigma_ratio1530 (x q i j k : ℕ) (QP : q.Prime) (Q : 5≤ q)
    (K : k+1≤ q) (A : x=3^i*q^j) :
    2*(k:ℤ)*upperDefect x≤((k:ℤ)+3)*(x:ℤ) := by
  have P := Nat.prime_three
  have PQ : (3:ℕ)≠q := by omega
  have C : ((3:ℕ)^i).Coprime (q^j) := (((Nat.coprime_primes P QP).mpr PQ).pow_left i).pow_right j
  have S : sg x=sg (3^i)*sg (q^j) := by
    rw [A]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime C
  have E:=mul_le_mul (sigma_geometric_ratio1530 3 i 2 P (by decide))
    (sigma_geometric_ratio1530 q j k QP K) (by positivity) (by positivity)
  have E' : 2*(k:ℤ)*(sg x:ℤ)≤3*((k:ℤ)+1)*(x:ℤ) := by
    rw [S,A]
    push_cast
    norm_num at E
    nlinarith only [E]
  unfold upperDefect
  nlinarith only [E']

private theorem shared_three_defect_contradiction1530 (x y c : ℕ)
    (X9 : 9∣x) (Xmin : 120≤ x) (XM : 30*c≤ x)
    (DQ : 20*productDefect x≤(x:ℤ)^2) (D : 12*defect x≤(c:ℤ)*(x:ℤ))
    (H : signedOddJump1430 x y) : False := by
  have Qg : productDefect y≤ productDefect x+(c:ℤ)*(x:ℤ) := by
    rcases H with ⟨N,T,S⟩|⟨N,T,S⟩
    · have R := (equal_jump_defects1330 x y 12 N T S).2.2
      change productDefect y=productDefect x-(12:ℤ)*defect x at R
      have W : 0≤ defect x := (small_defect_classification x).1
      have Xp : (0:ℤ)≤(c:ℤ)*(x:ℤ) := by positivity
      linarith only [R,W,Xp]
    · obtain ⟨_,E,R⟩:=equal_jump_defects1330 y x 12 N T S
      rw [←E] at R
      change productDefect x=productDefect y-(12:ℤ)*defect x at R
      linarith only [R,D]
  have N : y=x+12 ∨ x=y+12 := H.imp And.left And.left
  have Xp : (0:ℤ)< x := by omega
  have XY : 9*(x:ℤ)≤10*(y:ℤ) := by rcases N with N|N <;> omega
  have Y0 : y≠0 := by omega
  have S3 := singleton_product_defect_lower1430 y 3 (shared_three_is_singleton1530 x y Y0 X9 N)
  have S3' : (y:ℤ)^2≤9*productDefect y := by norm_num at S3; exact S3
  have B : 30*(c:ℤ)*(x:ℤ)≤(x:ℤ)^2 := by
    have F := mul_le_mul_of_nonneg_right (show (30:ℤ)*c≤ x by exact_mod_cast XM) Xp.le
    nlinarith only [F]
  have A : 12*productDefect y≤(x:ℤ)^2 := by linarith only [DQ,Qg,B]
  have Z:=pow_le_pow_left₀ (show (0:ℤ)≤9*(x:ℤ) by positivity) XY 2
  nlinarith only [S3',A,Z,sq_pos_of_pos Xp]

private theorem odd_three_power_times_prime_high1530 (q i y : ℕ) (QP : q.Prime) (Q : 5≤ q)
    (I : 2≤ i) (H : 17≤ q ∨ (3≤ i ∧ 7≤ q) ∨ 4≤ i)
    (J : signedOddJump1430 (3^i*q) y) : False := by
  let x:=3^i*q
  have X : x=3^i*q^1 := by simp [x]
  have PQ : (3:ℕ)≠q := by omega
  have D9 : 9∣x := dvd_mul_of_dvd_left (pow_dvd_pow 3 I) _
  have F27 : 27≤(3:ℕ)^(i+1) :=
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤ i+1 by omega))
  have L := three_power_lower_large1530 x q i 1 QP Q (by omega) (by decide) X
  rcases H with H|⟨HI,HQ⟩|H
  · have Xb : 120≤ x := (by decide : 120≤(3:ℕ)^2*17).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) I) H)
    have G125 : 125≤ q^(1+1) := (by decide : 125≤17^2).trans (Nat.pow_le_pow_left H _)
    have DX := large_components_product_defect_twentieth1530 x 3 q i 1 Nat.prime_three QP PQ
      (by omega) (by decide) X F27 G125
    have S := three_power_sigma_ratio1530 x q i 1 12 QP Q (by omega) X
    have W : 12*defect x≤(4:ℤ)*x := by
      unfold defect
      unfold upperDefect lowerDefect at *
      norm_num at S
      have Xp : (0:ℤ)≤ x := by positivity
      linarith only [L,S,Xp]
    exact shared_three_defect_contradiction1530 x y 4 D9 Xb Xb DX W J
  · have Xb : 150≤ x := (by decide : 150≤(3:ℕ)^3*7).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) HI) HQ)
    have F : (81:ℤ)≤(3:ℤ)^(i+1) := by
      exact_mod_cast (show 81≤(3:ℕ)^(i+1) from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 4≤ i+1))
    have G : (49:ℤ)≤(q:ℤ)^(1+1) := by exact_mod_cast Nat.pow_le_pow_left HQ 2
    have T : 20*((3:ℤ)^(i+1)+(q:ℤ)^(1+1)-1)≤(3:ℤ)^(i+1)*(q:ℤ)^(1+1) := by
      have E := mul_le_mul (show 61≤(3:ℤ)^(i+1)-20 by omega)
        (show 29≤(q:ℤ)^(1+1)-20 by omega) (by decide : (0:ℤ)≤29) (by omega)
      nlinarith only [E]
    have DX := general_twentieth_product_defect1530 x 3 q i 1 Nat.prime_three QP PQ
      (by omega) (by decide) X T
    have S := three_power_sigma_ratio1530 x q i 1 6 QP Q (by omega) X
    have W : 12*defect x≤(5:ℤ)*x := by
      unfold defect
      unfold upperDefect lowerDefect at *
      norm_num at S
      linarith only [L,S]
    exact shared_three_defect_contradiction1530 x y 5 D9 (by omega) Xb DX W J
  · have Xb : 210≤ x := (by decide : 210≤(3:ℕ)^4*5).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) H) Q)
    have F : (243:ℤ)≤(3:ℤ)^(i+1) := by
      exact_mod_cast (show 243≤(3:ℕ)^(i+1) from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 5≤ i+1))
    have G : (25:ℤ)≤(q:ℤ)^(1+1) := by exact_mod_cast Nat.pow_le_pow_left Q 2
    have T : 20*((3:ℤ)^(i+1)+(q:ℤ)^(1+1)-1)≤(3:ℤ)^(i+1)*(q:ℤ)^(1+1) := by
      have E := mul_le_mul (show 223≤(3:ℤ)^(i+1)-20 by omega)
        (show 5≤(q:ℤ)^(1+1)-20 by omega) (by decide : (0:ℤ)≤5) (by omega)
      nlinarith only [E]
    have DX := general_twentieth_product_defect1530 x 3 q i 1 Nat.prime_three QP PQ
      (by omega) (by decide) X T
    have S := all_two_power_upper_defect1530 x 3 q i 1 Nat.prime_three QP PQ (by decide) Q X
    have W : 12*defect x≤(7:ℤ)*x := by
      unfold defect
      unfold upperDefect lowerDefect at *
      have Xp : (0:ℤ)≤ x := by positivity
      linarith only [L,S,Xp]
    exact shared_three_defect_contradiction1530 x y 7 D9 (by omega) Xb DX W J

private theorem odd_three_times_any_other_prime_power_closed1530 (x y q i j : ℕ)
    (QP : q.Prime) (Q : 5≤ q) (I : 2≤ i) (J : 1≤ j) (X : x=3^i*q^j)
    (H : signedOddJump1430 x y) : False := by
  by_cases J2 : 2≤ j
  · exact odd_no_two_repeated_with_three1530 x y q i j QP Q I J2 X H
  have J1 : j=1 := by omega
  subst j
  rw [X,pow_one] at H
  by_cases T : 17≤ q ∨ (3≤ i ∧ 7≤ q) ∨ 4≤ i
  · exact odd_three_power_times_prime_high1530 _ _ _ QP Q I T H
  push Not at T
  have Im : i≤3 := by omega
  have Qm : q≤16 := by omega
  interval_cases i <;> interval_cases q <;> first | omega | exact (by decide : ¬Nat.Prime _) QP | skip
  all_goals
    rcases H with ⟨N,T,S⟩|⟨N,T,S⟩
    · subst y
      first | (revert T; decide) | (revert S; decide)
    · have E := congrArg (fun z : ℕ=> z-12) N
      change _ - 12 = y+12-12 at E
      rw [Nat.add_sub_cancel] at E
      rw [←E] at T S
      first | (revert T; decide) | (revert S; decide)


-- ThreeOddHighGeneral2130
private theorem three_odd_high_factor_exclusion2130 (x y z w k : ℕ) (s : ℤ)
    (K : 1≤ k) (X : x=3^(k+1)*z) (Y : y=3*w)
    (ZO : z%2=1) (WO : w%2=1) (Z3 : ¬3∣z) (W3 : ¬3∣w)
    (S : s=1 ∨ s= -1) (H : ThreeMomentJump2130 x y 12 12 s) : False := by
  let T:ℤ:=(3:ℤ)^k
  obtain ⟨N,P,SG⟩:=three_weighted_cofactor_rows2130 x y z w k s X Y Z3 W3 H
  change T*(z:ℤ)-(w:ℤ)=4*s at N
  change T*(z.totient:ℤ)-(w.totient:ℤ)=6*s at P
  change (9*T-1)*(sg z:ℤ)-8*(sg w:ℤ)=24*s at SG
  have TP (n:ℕ) : (3:ℤ)^n%2=1 := by
    induction n with
    | zero=> rfl
    | succ n IH=> rw [pow_succ,Int.mul_emod,IH]; decide
  have TO : T%2=1 := TP k
  have T3 : 3≤ T := by
    unfold T
    calc (3:ℤ)=(3:ℤ)^1 := by norm_num
         _≤ _ := pow_le_pow_right₀ (by decide) K
  have TD : (3:ℤ)∣T := dvd_pow_self 3 (by omega)
  have W1 : 2< w := by
    by_contra! L
    have B : w=1 := by omega
    have D3 : (3:ℤ)∣T*(z:ℤ) := dvd_mul_of_dvd_left TD _
    have G0 : 0≤ T*(z:ℤ) := mul_nonneg (by omega) (by positivity)
    rw [B] at N
    rcases S with rfl|rfl <;> norm_num at N <;> omega
  have Z1 : 2< z := by
    by_contra! L
    have B : z=1 := by omega
    rw [B,Nat.totient_one] at P
    obtain ⟨a,A⟩:=Nat.totient_even W1
    omega
  have ZE : Even z.totient := Nat.totient_even Z1
  have WE : Even w.totient := Nat.totient_even W1
  have PT : (T*(z.totient:ℤ))%4=(z.totient:ℤ)%4 := by
    have A : T%4=1 ∨ T%4=3 := by omega
    have B : (z.totient:ℤ)%4=0 ∨ (z.totient:ℤ)%4=2 := by obtain ⟨a,A⟩:=ZE; omega
    rw [Int.mul_emod]
    rcases A with A|A <;> rcases B with B|B <;> rw [A,B] <;> decide
  have P4 : z.totient%4=2 ∨ w.totient%4=2 := by
    have R := congrArg (fun a:ℤ=> a%4) P
    change (T*(z.totient:ℤ)-(w.totient:ℤ))%4=(6*s)%4 at R
    rw [Int.sub_emod,PT] at R
    obtain ⟨a,A⟩:=ZE
    obtain ⟨b,B⟩:=WE
    rcases S with rfl|rfl <;> norm_num at R <;> omega
  have reject3 (v q j : ℕ) (V3 : ¬3∣v) (V : v=q^j) (J : 0< j) : q≠3 := by
    intro I
    apply V3
    rw [V,←I]
    exact dvd_pow_self q (by omega)
  rcases P4 with ZP|WP
  · obtain ⟨q,j,QP,Q4,J,E⟩:=odd_totient_two_exact_prime_power z ZO ZP
    have Q3:=reject3 z q j Z3 E J
    have Q5 : 5≤ q := by have :=QP.two_le; omega
    have A : x=3^(k+1)*q^j := by rw [X,E]
    have L : signedOddJump1430 x y := by
      obtain ⟨D,P,U⟩:=H
      rcases S with rfl|rfl
      · right; norm_num at D P U; omega
      · left; norm_num at D P U; omega
    exact odd_three_times_any_other_prime_power_closed1530 x y q (k+1) j QP Q5 (by omega) J A L
  · obtain ⟨q,j,QP,Q4,J,E⟩:=odd_totient_two_exact_prime_power w WO WP
    have Q3:=reject3 w q j W3 E J
    obtain ⟨e,Ek⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [Ek] at E
    exact smaller_ternary_cofactor_prime_power_impossible2130 z w q e T s QP Q4 Q3 E T3 TD S N P SG

private theorem three_odd_high_exclusion2130 (x y : ℕ) (s : ℤ)
    (X : 9∣x) (XO : x%2=1) (S : s=1 ∨ s= -1)
    (H : ThreeMomentJump2130 x y 12 12 s) : False := by
  let i:=x.factorization 3
  let z:=x/3^i
  have D (k : ℕ) : 3^k∣x ↔ k ≤ i := Nat.prime_three.pow_dvd_iff_le_factorization (by omega)
  have I : 2 ≤ i := (D 2).mp X
  have E : x=3^i*z := (Nat.mul_div_cancel' ((D i).mpr le_rfl)).symm
  have ZO : z%2=1 := by
    by_contra! J
    have P : 2∣x := by rw [E]; exact dvd_mul_of_dvd_right (by omega : 2∣z) _
    omega
  have Z3 : ¬3∣z := by
    intro P
    have D0 : (3:ℕ)^(i+1)∣x := by rw [E,pow_succ]; exact Nat.mul_dvd_mul_left _ P
    have C := (D (i+1)).mp D0
    omega
  obtain ⟨Y3,Y9⟩:=three_deep_shape2130 x y 12 12 s X (Or.inl ⟨rfl,rfl⟩) S H
  obtain ⟨w,W⟩:=Y3
  have W3 : ¬3∣w := by intro P; apply Y9; rw [W]; exact Nat.mul_dvd_mul_left _ P
  have WO : w%2=1 := by
    have M:=H.1
    rw [W] at M
    rcases S with rfl|rfl <;> norm_num at M <;> omega
  have J : i-1+1=i := by omega
  have F : x=3^(i-1+1)*z := by rwa [J]
  exact three_odd_high_factor_exclusion2130 x y z w (i-1) s (by omega) F W ZO WO Z3 W3 S H


-- ThreeOddGlobal2130
private theorem three_no_odd_common_pair2130 (n m : ℕ) (N3 : 3∣n) (NO : n%2=1)
    (M : m=n+12) (P : m.totient=n.totient+12) (S : sg m=sg n+12) : False := by
  have MO : m%2=1 := by omega
  by_cases N9 : 9∣n
  · apply three_odd_high_exclusion2130 n m (-1) N9 NO (Or.inr rfl)
    unfold ThreeMomentJump2130
    norm_num
    omega
  by_cases M9 : 9∣m
  · apply three_odd_high_exclusion2130 m n 1 M9 MO (Or.inl rfl)
    unfold ThreeMomentJump2130
    norm_num
    omega
  have M3 : 3∣m := by omega
  obtain ⟨u,U⟩:=N3
  obtain ⟨v,V⟩:=M3
  have U3 : ¬3∣u := by intro H; apply N9; rw [U]; exact Nat.mul_dvd_mul_left _ H
  have V3 : ¬3∣v := by intro H; apply M9; rw [V]; exact Nat.mul_dvd_mul_left _ H
  have UC : (3:ℕ).Coprime u := Nat.prime_three.coprime_iff_not_dvd.mpr U3
  have VC : (3:ℕ).Coprime v := Nat.prime_three.coprime_iff_not_dvd.mpr V3
  have UP : n.totient=2*u.totient := by rw [U,Nat.totient_mul UC,show Nat.totient 3=2 by decide]
  have VP : m.totient=2*v.totient := by rw [V,Nat.totient_mul VC,show Nat.totient 3=2 by decide]
  have US : sg n=4*sg u := by
    have E : sg (3*u)=sg 3*sg u := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime UC
    rw [U,E,show sg 3=4 by decide]
  have VS : sg m=4*sg v := by
    have E : sg (3*v)=sg 3*sg v := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime VC
    rw [V,E,show sg 3=4 by decide]
  rw [UP,VP] at P
  rw [US,VS] at S
  exact three_singleton_cores_no_pair2130 u v (by omega) U3 V3 (by omega) (by omega) (by omega)


-- ThreeCommonGlobal2130
private theorem three_no_twice_odd_common_pair2130 (n m : ℕ)
    (N3 : 3∣n) (N4 : n%4=2)
    (M : m=n+12) (P : m.totient=n.totient+12) (S : sg m=sg n+12) : False := by
  let a:=n/2
  let b:=m/2
  have N : n=2*a := by unfold a; omega
  have E : m=2*b := by unfold b; omega
  have AO : a%2=1 := by unfold a; omega
  have BO : b%2=1 := by unfold b; omega
  rw [N,E] at P S M
  have C := twice_odd_cores_coprime a b AO BO M P S
  have X : 3∣a := by rw [N] at N3; omega
  have Y : 3∣b := by omega
  have G := Nat.dvd_gcd X Y
  rw [C.gcd_eq_one] at G
  exact (by decide : ¬(3:ℕ)∣1) G

private theorem three_not_dividing_any_gap12_pair2130 (n m : ℕ)
    (M : m=n+12) (P : m.totient=n.totient+12) (S : sg m=sg n+12) :
    ¬3∣n ∧ ¬3∣m := by
  have Np : 0< n := by
    by_contra! N
    have W : n=0 := by omega
    subst n
    subst m
    exact (by decide : (12:ℕ).totient ≠ (0:ℕ).totient+12) P
  have H : ¬3∣n := by
    intro N3
    by_cases C : n%2=1
    · exact three_no_odd_common_pair2130 n m N3 C M P S
    by_cases D : 4∣n
    · exact three_no_four_times_common_pair2130 n m Np N3 D M P S
    exact three_no_twice_odd_common_pair2130 n m N3 (by omega) M P S
  exact ⟨H,by intro G; apply H; omega⟩


-- FourGlobal2130
private theorem odd_ge_three_of_ne_one2130 (u : ℕ) (H : u%2=1) (N : u≠1) : 2< u := by omega

private theorem four_high_coprime_three_closed2130 (x y : ℕ) (s : ℤ)
    (X8 : 8∣x) (Xp : 0< x) (Y4 : 4∣y) (Y8 : ¬8∣y) (Y3 : ¬3∣y)
    (S : s=1 ∨ s= -1) (H : ThreeMomentJump2130 x y 12 12 s) : False := by
  let i:=x.factorization 2
  let u:=x/2^i
  let k:=i-2
  let T:ℤ:=(2:ℤ)^k
  have D (k : ℕ) : 2^k∣x ↔ k ≤ i := Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
  have I : 3 ≤ i := (D 3).mp X8
  have E : x=2^i*u := (Nat.mul_div_cancel' ((D i).mpr le_rfl)).symm
  have UO : u%2=1 := by
    by_contra! R
    have B : (2:ℕ)^(i+1)∣x := by
      rw [E,pow_succ]
      exact Nat.mul_dvd_mul_left _ (by omega : 2∣u)
    have V := (D (i+1)).mp B
    omega
  obtain ⟨v,V⟩:=Y4
  have VO : v%2=1 := by omega
  have V3 : ¬3∣v := by intro P; apply Y3; rw [V]; exact dvd_mul_of_dvd_right P _
  have J : k+2=i := by unfold k; omega
  have K : 1≤ k := by unfold k; omega
  have F : x=2^(k+2)*u := by rwa [J]
  obtain ⟨N,P,G⟩:=three_four_cofactor_rows2130 x y u v k s F V UO VO H
  change T*(u:ℤ)-(v:ℤ)=3*s at N
  change T*(u.totient:ℤ)-(v.totient:ℤ)=6*s at P
  change (8*T-1)*(sg u:ℤ)-7*(sg v:ℤ)=12*s at G
  by_cases C : k=1 ∧ u=1
  · have T2 : T=2 := by simp [T,C.1]
    rw [T2,C.2] at N
    rw [T2,C.2,Nat.totient_one] at P
    rcases S with rfl|rfl
    · omega
    · have R : v=5 := by omega
      rw [R,show Nat.totient 5=4 by decide] at P
      omega
  have B : (4:ℤ)∣T*(u.totient:ℤ) := by
    by_cases K2 : 2≤ k
    · exact dvd_mul_of_dvd_left (show 4∣T by unfold T; exact pow_dvd_pow 2 K2) _
    · have Fk : k=1 := Nat.le_antisymm (by omega) K
      have U : 2< u := odd_ge_three_of_ne_one2130 u UO (fun L=> C ⟨Fk,L⟩)
      have TD : (2:ℤ)∣T := dvd_pow_self 2 (by omega)
      obtain ⟨a,A⟩:=TD
      obtain ⟨b,B⟩:=Nat.totient_even U
      rw [A,B]
      push_cast
      exact ⟨a*(b:ℤ),by ring⟩
  have VP : v.totient%4=2 := by rcases S with rfl|rfl <;> omega
  obtain ⟨q,j,QP,Q4,J,E⟩:=odd_totient_two_exact_prime_power v VO VP
  have Q3 : q≠3 := by
    intro I
    apply V3
    rw [E,←I]
    exact dvd_pow_self q (by omega)
  obtain ⟨e,Ek⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  rw [Ek] at E
  exact four_prime_cofactor_excluded2130 u v q e k s QP Q4 Q3 E K S N P G

private theorem four_not_dividing_any_gap12_pair2130 (n m : ℕ)
    (M : m=n+12) (P : m.totient=n.totient+12) (S : sg m=sg n+12) :
    ¬4∣n ∧ ¬4∣m := by
  have Z:=three_not_dividing_any_gap12_pair2130 n m M P S
  have N0 : 0< n := by by_contra! L; apply Z.1; omega
  have H : ¬4∣n := by
    intro N4
    have M4 : 4∣m := by omega
    by_cases N8 : 8∣n
    · have M8 : ¬8∣m := by omega
      apply four_high_coprime_three_closed2130 n m (-1) N8 N0 M4 M8 Z.2 (Or.inr rfl)
      unfold ThreeMomentJump2130
      omega
    · have M8 : 8∣m := by omega
      apply four_high_coprime_three_closed2130 m n 1 M8 (by omega) N4 N8 Z.1 (Or.inl rfl)
      unfold ThreeMomentJump2130
      omega
  exact ⟨H,by intro G; apply H; omega⟩

end A056777.Global


namespace A056777.Global

theorem a056777_avoids_three_and_four2130 (n : ℕ) (H : OeisA56777.A n) :
    (¬3∣n) ∧ (¬4∣n) ∧ (¬3∣n+12) ∧ (¬4∣n+12) := by
  have P := H.2.2.1
  have S : sg (n+12)=sg n+12 := H.2.2.2
  have T:=three_not_dividing_any_gap12_pair2130 n (n+12) rfl P S
  have F:=four_not_dividing_any_gap12_pair2130 n (n+12) rfl P S
  exact ⟨T.1,F.1,T.2,F.2⟩

theorem a056777_mod_twelve2130 (n : ℕ) (H : OeisA56777.A n) :
    n%12=1 ∨ n%12=2 ∨ n%12=5 ∨ n%12=7 ∨ n%12=10 ∨ n%12=11 := by
  have A:=a056777_avoids_three_and_four2130 n H
  have D : n%3≠0 := by omega
  have E : n%4≠0 := by omega
  omega

end A056777.Global
/-!
## A056777: reduction to two coprime odd-core problems

Every pair with both moment increments equal to twelve avoids multiples of
three and four. The remaining cases are odd endpoints and twice-odd endpoints.
In the first case the endpoints are coprime; in the second their odd cores are
coprime. This is a reduction, not a proof of the remaining hypotheses.
-/
namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R3

def H1 : Prop :=
  ∀ n : ℕ, OeisA56777.A n → n % 2 = 1 → n.Coprime (n+12) →
    OeisA56777.ComesFromPrimeQuadruple n

def H2 : Prop :=
  ∀ n : ℕ, OeisA56777.A n → n % 4 = 2 → (n/2).Coprime ((n+12)/2) →
    OeisA56777.ComesFromPrimeQuadruple n

theorem main : H1 → H2 → type_of% @OeisA56777.comesFromPrimeQuadruple_of_a := by
  intro h1 h2 n H
  have E := A056777.Global.a056777_avoids_three_and_four2130 n H
  by_cases O : n%2=1
  · apply h1 n H O
    rw [Nat.add_comm n 12,Nat.coprime_add_self_right]
    have N2 : (2:ℕ).Coprime n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have N3 : (3:ℕ).Coprime n := Nat.prime_three.coprime_iff_not_dvd.mpr E.1
    have D : (12:ℕ).Coprime n := (N2.pow_left 2).mul_left N3
    exact D.symm
  · have N4 : n%4=2 := by omega
    let a:=n/2
    have N : n=2*a := by unfold a; omega
    have A0 : a%2=1 := by unfold a; omega
    have A3 : ¬3∣a := by intro I; apply E.1; rw [N]; exact dvd_mul_of_dvd_right I _
    have A2 : (2:ℕ).Coprime a := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have A3' : (3:ℕ).Coprime a := Nat.prime_three.coprime_iff_not_dvd.mpr A3
    have M : (n+12)/2=a+6 := by omega
    have D : (6:ℕ).Coprime a := A2.mul_left A3'
    apply h2 n H N4
    change a.Coprime ((n+12)/2)
    rw [M,Nat.add_comm a 6,Nat.coprime_add_self_right]
    exact D.symm

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R3

