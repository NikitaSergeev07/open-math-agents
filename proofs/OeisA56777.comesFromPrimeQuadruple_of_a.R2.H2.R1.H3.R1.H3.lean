import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.List.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs

/-! The two-square, five-factor partner case. -/

-- Proof component: ThreeCore

namespace A056777

set_option maxHeartbeats 1500000 in
theorem three_parameters {p r q a d b t δ : ℤ}
    (hp : 5≤ p) (hr : 5≤ r) (ha : 23≤ a) (hd : 7*a≤ d)
    (ht : 1≤ t) (dδ : -12≤δ ∧ δ≤12)
    (Q : p+q-1=r*t)
    (D : p*t=(r-1)*(d-a+1)+b)
    (K : q+2*p+1=b+(2*r+1)*d+(2*r^2+1)*a+(2*r+1))
    (M : r^2*b=p^2*q+δ) :
    let k := r-p
    let L := p^2*t-r*b
    p<r ∧ 0<L ∧ r*L=p^2*(p-1)-δ ∧
      k*r*b=p^2*((r+2)*d+(2*r^2+r)*a)+k*(p^2-L) ∧
      (3*r*a≤ d → k*r*b<p^2*((r+3)*d+(2*r^2+r)*a)) ∧
      r ∣ k^2*(k+1)+δ ∧
      p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a))+δ*b=L^2 := by
  dsimp only
  let k := r-p
  let L := p^2*t-r*b
  change p<r ∧ 0<L ∧ r*L=p^2*(p-1)-δ ∧
    k*r*b=p^2*((r+2)*d+(2*r^2+r)*a)+k*(p^2-L) ∧
    (3*r*a≤ d → k*r*b<p^2*((r+3)*d+(2*r^2+r)*a)) ∧
    r ∣ k^2*(k+1)+δ ∧
    p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a))+δ*b=L^2
  have K1 : k*(t-1)=(r+2)*d+(2*r^2+r)*a := by
    dsimp [k]; linear_combination K-Q-D
  have KP : 0<k := by
    have ap : 0<a := by omega
    have dp : 0<d := by omega
    have rp : 0<r := by omega
    have P := (show 0<(r+2)*d+(2*r^2+r)*a by positivity)
    rw [← K1] at P
    rcases mul_pos_iff.mp P with H|H <;> linarith
  have F : r*L=p^2*(p-1)-δ := by dsimp [L]; linear_combination -p^2*Q-M
  have Lp : 0<L := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0≤ r by omega) h
    have P : 25≤ p^2 := by nlinarith only [sq_nonneg (p-5),hp]
    have G := mul_le_mul P (show 4≤ p-1 by omega) (by decide : (0:ℤ)≤4) (sq_nonneg p)
    nlinarith only [H,G,F,dδ.2]
  have C : k*r*b=p^2*((r+2)*d+(2*r^2+r)*a)+k*(p^2-L) := by
    dsimp [L,k]; dsimp [k] at K1
    linear_combination p^2*K1
  have B : 3*r*a≤ d → k*r*b<p^2*((r+3)*d+(2*r^2+r)*a) := by
    intro h
    have H := mul_le_mul_of_nonneg_left (show 1≤3*a by omega) (show 0≤ r by omega)
    have J := mul_lt_mul_of_pos_left (show k<d by dsimp [k]; nlinarith only [H,h,hp])
      (show 0<p^2 by positivity)
    have G := mul_pos KP Lp
    nlinarith only [C,J,G]
  have ED : r∣ k^2*(k+1)+δ := by
    refine ⟨r^2-(3*k+1)*r+3*k^2+2*k-L,?_⟩
    dsimp [k]
    linear_combination F
  have Dsq : (p*((r-1)*(d-a+1)+b))^2 = (r*b+L)^2 := by
    congr 1
    dsimp [L]
    linear_combination -p*D
  have E : p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a))+δ*b=L^2 := by
    linear_combination Dsq+p^2*b*K+b*M+2*b*F
  exact ⟨by dsimp [k] at KP; omega,Lp,F,C,B,ED,E⟩

set_option maxHeartbeats 1500000 in
theorem three_singleton_inequalities {x y z : ℤ}
    (x5 : 5≤ x) (y7 : 7≤ y) (z11 : 11≤ z) :
    23≤ x+y+z ∧ 2≤ x*y*z ∧ 7*(x+y+z)≤ x*y+x*z+y*z ∧
    3*(x+y+z)*(x*y*z)≤ (x*y+x*z+y*z)^2 := by
  have A := mul_le_mul x5 y7 (by decide : (0:ℤ)≤7) (show 0≤ x by omega)
  have B := mul_le_mul A z11 (by decide : (0:ℤ)≤11) (show 0≤ x*y by positivity)
  have C := mul_nonneg (show 0≤ x-5 by omega) (show 0≤ y-7 by omega)
  have D := mul_nonneg (show 0≤ x-5 by omega) (show 0≤ z-11 by omega)
  have E := mul_nonneg (show 0≤ y-7 by omega) (show 0≤ z-11 by omega)
  refine ⟨by omega,by nlinarith only [B],?_,?_⟩
  · nlinarith only [x5,y7,z11,C,D,E]
  · nlinarith only [sq_nonneg (x*y-x*z),sq_nonneg (x*y-y*z),sq_nonneg (x*z-y*z)]


set_option maxHeartbeats 1500000 in
theorem three_twin_reverse_impossible {p r L a d b : ℤ}
    (hp : 5≤ p) (hr : r=p+2) (ha : 23≤ a) (hd : 7*a≤ d) (hb : 2≤ b)
    (F : r*L=p^2*(p-1)+12)
    (K : 2*r*b=p^2*((r+2)*d+(2*r^2+r)*a)+2*(p^2-L))
    (E : p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a))-12*b=L^2) :
    False := by
  have pp : 0<p := by omega
  have rp : 0<r := by omega
  have dp : 0<d := by omega
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have LL : L=p^2-3*p+6 := by
    have H : r*(L-(p^2-3*p+6))=0 := by rw [hr] at F ⊢; linear_combination F
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt rp))
  have bl : p^2*d<2*b := by
    have A : 0<p^2*(2*d+(2*r^2+r)*a) := by positivity
    have B : 0<3*p-6 := by omega
    have H : 0<r*(2*b-p^2*d) := by nlinarith only [K,A,B,LL]
    rcases mul_pos_iff.mp H with H|H <;> linarith
  have RL : 2*(r-1)^2<3*p^2 := by
    have H := mul_nonneg (show 0≤ p-5 by omega) (show 0≤ p+1 by omega)
    rw [hr]
    nlinarith only [H]
  have F1 := mul_lt_mul_of_pos_right bl (show 0<3*d by positivity)
  have F2 := mul_lt_mul_of_pos_right RL (show 0<d^2 by positivity)
  have F3 : (d-a+1)^2≤ d^2 := by
    have H := mul_nonneg (show 0≤ a-1 by omega) (show 0≤2*d-a+1 by omega)
    nlinarith only [H]
  have F4 := mul_le_mul_of_nonneg_left F3 (show 0≤ (r-1)^2 by positivity)
  have F5 : 0<(r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a) → False := by
    intro H
    have N : 0<b*((2*r^2+2*r-1)*a) := by
      have U : 0<2*r^2+2*r-1 := by nlinarith only [sq_nonneg r,hr,hp]
      exact mul_pos bp (mul_pos U ap)
    nlinarith only [F1,F2,F4,N,H]
  have W : 0<p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a)) := by
    nlinarith only [E,bp,sq_nonneg L]
  rcases mul_pos_iff.mp W with H|H
  · exact F5 H.2
  · nlinarith only [H.1,sq_nonneg p]

end A056777

-- Proof component: ThreeLarge

namespace A056777

set_option maxHeartbeats 3000000 in
theorem three_large_defect {p r k a d b L δ : ℤ}
    (hp : 5≤ p) (hr : 200≤ r) (pr : p<r) (hk : 18≤ k) (ha : 23≤ a)
    (hb : 2≤ b) (hd : 7*a≤ d) (AG : 3*a*b≤ d^2)
    (D : -12≤δ ∧ δ≤12)
    (F : r*L=p^2*(p-1)-δ)
    (B : 3*r*a≤ d → k*r*b<p^2*((r+3)*d+(2*r^2+r)*a))
    (E : p^2*((r-1)^2*(d-a+1)^2-b*(3*d+(2*r^2+2*r-1)*a))+δ*b=L^2) :
    False := by
  let Z := (r-1)*(d-a+1)
  let V := (2*r^2+2*r-1)*a*b
  let P := Z^2-3*b*d-V
  have E' : p^2*P+δ*b=L^2 := by dsimp [P,Z,V]; linear_combination E
  have pp : 0<p := by omega
  have rp : 0<r := by omega
  have rp1 : 0<r-1 := by omega
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have dp : 0<d := by omega
  have zp : 0<Z := by dsimp [Z]; exact mul_pos rp1 (by omega)
  have pd : 0<r*d := by positivity
  have r2 : 0<r^2 := by positivity
  have d2 : 0<d^2 := by positivity
  have basic1 : 200*r≤ r^2 := by
    have H := mul_nonneg (show 0≤ r-200 by omega) rp.le
    nlinarith only [H]
  have middle : 100*V≤67*r^2*d^2 := by
    have J : 100*(2*r^2+2*r-1)≤201*r^2 := by nlinarith only [basic1]
    have K := mul_le_mul_of_nonneg_right J (show 0≤ a*b by positivity)
    have H := mul_le_mul_of_nonneg_left AG (show 0≤67*r^2 by positivity)
    dsimp [V]
    nlinarith only [K,H]
  have Zlo : 50*P≥ r^2*d^2 := by
    by_cases h : d<3*r*a
    · have R : 1400*Z≥1194*(r*d) := by
        have G := mul_le_mul (show 199*r≤200*(r-1) by omega)
          (show 6*d≤7*(d-a+1) by omega) (by positivity) (by positivity)
        dsimp [Z]
        nlinarith only [G]
      have S : 72*r^2*d^2≤100*Z^2 := by
        have J := mul_nonneg (sub_nonneg.mpr R)
          (show 0≤1400*Z+1194*(r*d) by positivity)
        have Q : 0<r^2*d^2 := by positivity
        nlinarith only [J,Q]
      have U : 600*(b*d)≤3*r^2*d^2 := by
        have G := mul_lt_mul_of_pos_right h bp
        have H := mul_le_mul_of_nonneg_left AG rp.le
        have J := mul_le_mul_of_nonneg_right basic1 d2.le
        nlinarith only [G,H,J]
      dsimp [P]
      nlinarith only [middle,S,U,(show 0<r^2*d^2 by positivity)]
    · have R : 120000*Z≥119201*(r*d) := by
        have I : 600*a≤ d := by
          have H := mul_le_mul_of_nonneg_right hr ap.le
          nlinarith only [H,h]
        have G := mul_le_mul (show 199*r≤200*(r-1) by omega)
          (show 599*d≤600*(d-a+1) by omega) (by positivity) (by positivity)
        dsimp [Z]
        nlinarith only [G]
      have S : 98*r^2*d^2≤100*Z^2 := by
        have J := mul_nonneg (sub_nonneg.mpr R)
          (show 0≤120000*Z+119201*(r*d) by positivity)
        have Q : 0<r^2*d^2 := by positivity
        nlinarith only [J,Q]
      have U : 600*(b*d)≤57*r^2*d^2 := by
        -- The factor multiplying k here is r*b, not r*d.
        have X := mul_le_mul_of_nonneg_right hk (show 0≤ r*b by positivity)
        have A := mul_le_mul_of_nonneg_left (show 3*r*a≤ d by omega)
          (show 0≤ p^2*(2*r+1) by positivity)
        have O : 54*r*b<p^2*(5*r+10)*d := by nlinarith only [X,A,B (by omega)]
        have Q : 10*(5*r+10)≤51*r := by omega
        have Q1 := mul_le_mul_of_nonneg_right Q (show 0≤ p^2*d by positivity)
        have mult : 0<r*(51*p^2*d-540*b) := by nlinarith only [O,Q1]
        have g : 540*b<51*p^2*d := by
          rcases mul_pos_iff.mp mult with H|H <;> linarith
        have H1 := mul_lt_mul_of_pos_right g dp
        have H2 := mul_pos (show 0<r-p by omega) (show 0<r+p by positivity)
        have H3 : p^2≤ r^2 := by nlinarith only [H2]
        have H4 := mul_le_mul_of_nonneg_right H3 d2.le
        nlinarith only [H1,H4,(show 0<r^2*d^2 by positivity)]
      dsimp [P]
      nlinarith only [middle,S,U,(show 0<r^2*d^2 by positivity)]
  have Pbig : r^2*b<P := by
    have H := mul_le_mul_of_nonneg_left AG r2.le
    have J := mul_le_mul_of_nonneg_right ha (show 0≤ r^2*b by positivity)
    nlinarith only [Zlo,H,J,(show 0<r^2*b by positivity)]
  have p2 : 25≤ p^2 := by nlinarith only [sq_nonneg (p-5),hp]
  have AN : 0<L := by
    by_contra! h
    have A := mul_nonpos_of_nonneg_of_nonpos rp.le h
    have B := mul_le_mul p2 (show 4≤ p-1 by omega) (by decide : (0:ℤ)≤4) (sq_nonneg p)
    nlinarith only [A,B,F,D.2]
  have AL : L<p^2 := by
    by_contra! h
    have T := mul_le_mul_of_nonneg_left h rp.le
    have O := mul_lt_mul_of_pos_right pr (show 0<p^2 by positivity)
    nlinarith only [T,O,F,D.1,p2]
  have Lsq : L^2<p^4 := by
    have H := mul_pos (sub_pos.mpr AL) (show 0<p^2+L by positivity)
    nlinarith only [H]
  have pt : p^2≤ r^2 := by
    have H := mul_pos (show 0<r-p by omega) (show 0<r+p by positivity)
    nlinarith only [H]
  have H := mul_le_mul_of_nonneg_right D.1 bp.le
  have J := mul_lt_mul_of_pos_left Pbig (show 0<p^2 by positivity)
  have K := mul_le_mul_of_nonneg_right pt (show 0≤ p^2*b by positivity)
  have G := mul_le_mul_of_nonneg_right hb (show 0≤ p^4-12 by
    have H := mul_le_mul p2 p2 (by decide : (0:ℤ)≤25) (sq_nonneg p)
    nlinarith only [H])
  have p4 : 24≤ p^4 := by
    have H := mul_le_mul p2 p2 (by decide : (0:ℤ)≤25) (sq_nonneg p)
    nlinarith only [H]
  nlinarith only [H,J,K,G,p4,Lsq,E']

end A056777

-- Proof component: ThreeBridge

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 3500000 in
theorem three_singleton_small_obligation {p q r x y z : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp5 : 5≤ p) (hr5 : 5≤ r) (hx5 : 5≤ x) (xy : x<y) (yz : y<z)
    (pQ : (p^2).Coprime q) (rX : (r^2).Coprime (x*y*z))
    (xY : x.Coprime y) (xyZ : (x*y).Coprime z)
    (C : (p^2*q).Coprime (r^2*(x*y*z)))
    (W : p^2*q+12=r^2*(x*y*z) ∨ r^2*(x*y*z)+12=p^2*q)
    (T : (p^2*q).totient+r^2*(x*y*z)=(r^2*(x*y*z)).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^2*(x*y*z)=(ArithmeticFunction.sigma 1) (r^2*(x*y*z))+p^2*q) :
    let k := (r:ℤ)-p
    let a := (x:ℤ)+y+z
    let d := (x:ℤ)*y+x*z+y*z
    let b := (x:ℤ)*y*z
    ∃ (δ L : ℤ), (δ=12 ∨ δ=-12) ∧ (δ=-12 → k≠2) ∧ p<r ∧ (r<200 ∨ k<18) ∧
      (r:ℤ) ∣ k^2*(k+1)+δ ∧ (r:ℤ)*L=(p:ℤ)^2*((p:ℤ)-1)-δ ∧
      k*(r:ℤ)*b=(p:ℤ)^2*(((r:ℤ)+2)*d+(2*(r:ℤ)^2+r)*a)+k*((p:ℤ)^2-L) ∧
      (p:ℤ)^2*(((r:ℤ)-1)^2*(d-a+1)^2-b*(3*d+(2*(r:ℤ)^2+2*r-1)*a))+δ*b=L^2 := by
  let M := r^2*(x*y*z)
  let N := p^2*q
  let a := (x:ℤ)+y+z
  let d := (x:ℤ)*y+x*z+y*z
  let b := (x:ℤ)*y*z
  change ∃ (δ L : ℤ), (δ=12 ∨ δ=-12) ∧ (δ=-12 → (r:ℤ)-p≠2) ∧ p<r ∧
    (r<200 ∨ (r:ℤ)-p<18) ∧ (r:ℤ) ∣ ((r:ℤ)-p)^2*((r:ℤ)-p+1)+δ ∧
      (r:ℤ)*L=(p:ℤ)^2*((p:ℤ)-1)-δ ∧
      ((r:ℤ)-p)*(r:ℤ)*b=(p:ℤ)^2*(((r:ℤ)+2)*d+(2*(r:ℤ)^2+r)*a)+((r:ℤ)-p)*((p:ℤ)^2-L) ∧
      (p:ℤ)^2*(((r:ℤ)-1)^2*(d-a+1)^2-b*(3*d+(2*(r:ℤ)^2+2*r-1)*a))+δ*b=L^2
  have hy7 : 7≤ y := by
    have H := Nat.odd_iff.mp (hy.odd_of_ne_two (by omega))
    omega
  have hz11 : 11≤ z := by
    by_contra! h
    have H := Nat.odd_iff.mp (hz.odd_of_ne_two (by omega))
    have Z : z=9 := by omega
    rw [Z] at hz
    norm_num at hz
  have PM : (M:ℤ)=(r:ℤ)^2*b := by rfl
  have PN : (N:ℤ)=(p:ℤ)^2*q := by rfl
  have Dm : (M:ℤ)-(M.totient:ℤ)=(r:ℤ)*(((r:ℤ)-1)*(d-a+1)+b) := by
    unfold M a d b
    rw [Nat.totient_mul rX,Nat.totient_mul xyZ,Nat.totient_mul xY,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime hx,Nat.totient_prime hy,Nat.totient_prime hz]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hx.one_le,Nat.cast_sub hy.one_le,Nat.cast_sub hz.one_le]
    ring
  have Km : (M.totient:ℤ)+((ArithmeticFunction.sigma 1) M:ℤ)-2*(M:ℤ)=b+(2*(r:ℤ)+1)*d+(2*(r:ℤ)^2+1)*a+(2*(r:ℤ)+1) := by
    unfold M a d b
    rw [Nat.totient_mul rX,Nat.totient_mul xyZ,Nat.totient_mul xY,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime hx,Nat.totient_prime hy,Nat.totient_prime hz,
      isMultiplicative_sigma.map_mul_of_coprime rX,isMultiplicative_sigma.map_mul_of_coprime xyZ,
      isMultiplicative_sigma.map_mul_of_coprime xY,sigma_one_apply_prime_pow (i:=2) hr,
      ← pow_one x, sigma_one_apply_prime_pow hx,← pow_one y,sigma_one_apply_prime_pow hy,
      ← pow_one z,sigma_one_apply_prime_pow hz]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hx.one_le,Nat.cast_sub hy.one_le,Nat.cast_sub hz.one_le]
    ring
  have Dn : (N:ℤ)-(N.totient:ℤ)=(p:ℤ)*((p:ℤ)+q-1) := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Kn : (N.totient:ℤ)+((ArithmeticFunction.sigma 1) N:ℤ)-2*(N:ℤ)=(q:ℤ)+2*(p:ℤ)+1 := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq,
      isMultiplicative_sigma.map_mul_of_coprime pQ,sigma_one_apply_prime_pow (i:=2) hp,
      ← pow_one q, sigma_one_apply_prime_pow hq]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Ti : (N.totient:ℤ)+(M:ℤ)=(M.totient:ℤ)+(N:ℤ) := by exact_mod_cast T
  have Yi : ((ArithmeticFunction.sigma 1) N:ℤ)+(M:ℤ)=((ArithmeticFunction.sigma 1) M:ℤ)+(N:ℤ) := by exact_mod_cast Y
  have D0 : (p:ℤ)*((p:ℤ)+q-1)=(r:ℤ)*(((r:ℤ)-1)*(d-a+1)+b) := by linear_combination -Dn+Dm-Ti
  have K0 : (q:ℤ)+2*(p:ℤ)+1=b+(2*(r:ℤ)+1)*d+(2*(r:ℤ)^2+1)*a+(2*(r:ℤ)+1) :=
    by linear_combination -Kn+Km+Ti+Yi
  have dp : p∣ N := by unfold N; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have dr : r∣ M := by unfold M; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have C0 : r.Coprime p := ((C.of_dvd_left dp).of_dvd_right dr).symm
  have isC : IsCoprime (r:ℤ) (p:ℤ) := C0.isCoprime
  have E : (r:ℤ) ∣ (p:ℤ)*((p:ℤ)+q-1) := by rw [D0]; exact dvd_mul_right _ _
  obtain ⟨t,QT⟩ := isC.dvd_of_dvd_mul_left E
  have rp : (0:ℤ)<r := by exact_mod_cast hr.pos
  have D1 : (p:ℤ)*t=((r:ℤ)-1)*(d-a+1)+b := by
    have H : (r:ℤ)*((p:ℤ)*t-(((r:ℤ)-1)*(d-a+1)+b))=0 := by
      linear_combination D0-(p:ℤ)*QT
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt rp))
  have t1 : 1≤ t := by
    by_contra! h
    have P := mul_nonpos_of_nonneg_of_nonpos rp.le (show t≤0 by omega)
    have Q1 : (0:ℤ)<q := by exact_mod_cast hq.pos
    linarith only [P,Q1,QT,(show (5:ℤ)≤ p by exact_mod_cast hp5)]
  let δ := (M:ℤ)-(N:ℤ)
  have bd : δ=12 ∨ δ=-12 := by
    rcases W with H|H
    · have HI : (N:ℤ)+12=M := by exact_mod_cast H
      dsimp [δ]; omega
    · have HI : (M:ℤ)+12=N := by exact_mod_cast H
      dsimp [δ]; omega
  have dδ : -12≤δ ∧ δ≤12 := by omega
  have MA : (r:ℤ)^2*b=(p:ℤ)^2*q+δ := by dsimp [δ]; linarith only [PM,PN]
  obtain ⟨ha,hb,hd,AG⟩ := three_singleton_inequalities
    (by exact_mod_cast hx5 : (5:ℤ)≤ x) (by exact_mod_cast hy7 : (7:ℤ)≤ y)
    (by exact_mod_cast hz11 : (11:ℤ)≤ z)
  have hpI : (5:ℤ)≤ p := by exact_mod_cast hp5
  have hrI : (5:ℤ)≤ r := by exact_mod_cast hr5
  obtain ⟨pr,_,F,K,B,DVD,E0⟩ := three_parameters hpI hrI ha hd t1 dδ QT D1 K0 MA
  have notTwin : δ=-12 → (r:ℤ)-p≠2 := by
    intro H J
    have F' : (r:ℤ)*((p:ℤ)^2*t-r*b)=(p:ℤ)^2*((p:ℤ)-1)+12 := by rw [H] at F; linarith only [F]
    rw [J] at K
    rw [H] at E0
    exact three_twin_reverse_impossible hpI (by omega) ha hd hb F' K (by linarith only [E0])
  refine ⟨δ,(p:ℤ)^2*t-r*b,bd,notTwin,by exact_mod_cast pr,?_,DVD,F,K,E0⟩
  by_contra! H
  exact three_large_defect hpI (by exact_mod_cast H.1) pr H.2 ha hb hd AG dδ F B E0

end A056777

-- Proof component: ThreePairCore

namespace A056777

def allowedPairs : List (ℤ × ℕ × ℕ) :=
  [(12,19,23),(12,5,11),(12,19,47),(12,7,47),(12,67,109),(12,109,163),(12,83,157),(12,67,151),
   (-12,13,17),(-12,7,17),(-12,19,31),(-12,47,61),(-12,53,83),(-12,11,47),
   (-12,37,79),(-12,17,61),(-12,67,113)]

def FitsThreePair (k : ℕ) (δ : ℤ) : Prop :=
  ∀ p r : ℕ, 5≤ p → p.Prime → r.Prime → p+k=r → (r<200 ∨ k<18) →
    (r:ℤ) ∣ (k:ℤ)^2*((k:ℤ)+1)+δ → (δ,p,r) ∈ allowedPairs

theorem finite_pair_factoring {k : ℕ} {δ : ℤ} (l : List ℕ)
    (P : (l.prod:ℤ)=(k:ℤ)^2*((k:ℤ)+1)+δ)
    (Lp : ∀ x∈l, Nat.Prime x)
    (Test : ∀ x∈l, 5≤ x-k → (x-k).Prime → (x<200 ∨ k<18) →
      (δ,x-k,x) ∈ allowedPairs) : FitsThreePair k δ := by
  intro p r hp hpP hr Q bound D
  rw [←P] at D
  have E : r∣ l.prod := by exact_mod_cast D
  have G := mem_list_primes_of_dvd_prod hr.prime (fun a ha => (Lp a ha).prime) E
  have pr : r-k=p := by omega
  simpa only [pr] using Test r G (by omega) (by rwa [pr]) bound

end A056777

-- Proof component: PairP0

namespace A056777

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP2 : FitsThreePair 2 (12) := by
  apply finite_pair_factoring [2, 2, 2, 3] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP4 : FitsThreePair 4 (12) := by
  apply finite_pair_factoring [2, 2, 23] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP6 : FitsThreePair 6 (12) := by
  apply finite_pair_factoring [2, 2, 2, 3, 11] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP8 : FitsThreePair 8 (12) := by
  apply finite_pair_factoring [2, 2, 3, 7, 7] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP10 : FitsThreePair 10 (12) := by
  apply finite_pair_factoring [2, 2, 2, 139] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP12 : FitsThreePair 12 (12) := by
  apply finite_pair_factoring [2, 2, 3, 157] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP14 : FitsThreePair 14 (12) := by
  apply finite_pair_factoring [2, 2, 2, 3, 3, 41] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP16 : FitsThreePair 16 (12) := by
  apply finite_pair_factoring [2, 2, 1091] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitP18 : FitsThreePair 18 (12) := by
  apply finite_pair_factoring [2, 2, 2, 3, 257] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at Q

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitPSegment0 {j : ℕ} (h1 : 1≤ j) (h2 : j≤9) : FitsThreePair (2*j) (12) := by
  interval_cases j
  · exact fitP2
  · exact fitP4
  · exact fitP6
  · exact fitP8
  · exact fitP10
  · exact fitP12
  · exact fitP14
  · exact fitP16
  · exact fitP18

end A056777

-- Proof component: PairN0

namespace A056777

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN4 : FitsThreePair 4 (-12) := by
  apply finite_pair_factoring [2, 2, 17] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN6 : FitsThreePair 6 (-12) := by
  apply finite_pair_factoring [2, 2, 2, 2, 3, 5] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN8 : FitsThreePair 8 (-12) := by
  apply finite_pair_factoring [2, 2, 3, 47] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN10 : FitsThreePair 10 (-12) := by
  apply finite_pair_factoring [2, 2, 2, 2, 2, 2, 17] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN12 : FitsThreePair 12 (-12) := by
  apply finite_pair_factoring [2, 2, 3, 5, 31] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN14 : FitsThreePair 14 (-12) := by
  apply finite_pair_factoring [2, 2, 2, 2, 3, 61] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · decide

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN16 : FitsThreePair 16 (-12) := by
  apply finite_pair_factoring [2, 2, 5, 7, 31] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at P

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitN18 : FitsThreePair 18 (-12) := by
  apply finite_pair_factoring [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H P Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H
    · norm_num at H

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem fitNSegment0 {j : ℕ} (h1 : 2≤ j) (h2 : j≤9) : FitsThreePair (2*j) (-12) := by
  interval_cases j
  · exact fitN4
  · exact fitN6
  · exact fitN8
  · exact fitN10
  · exact fitN12
  · exact fitN14
  · exact fitN16
  · exact fitN18

end A056777

-- Proof component: ThreePairDirectFast

namespace A056777

private def CheckPair (δ : ℤ) (p r : ℕ) : Prop :=
  5≤ p → p<r → p.Prime → r.Prime → (δ=-12 → r-p≠2) →
    (r:ℤ) ∣ ((r:ℤ)-p)^2*((r:ℤ)-p+1)+δ → (δ,p,r)∈allowedPairs

private instance (δ : ℤ) (p r : ℕ) : Decidable (CheckPair δ p r) := by
  unfold CheckPair
  infer_instance

private def primes200 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem primes200_complete : ∀ p : Fin 200, p.val.Prime → p.val ∈ primes200 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem small_pos_cert : ∀ p r : Fin primes200.length, CheckPair 12 (primes200.get p) (primes200.get r) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem small_neg_cert : ∀ p r : Fin primes200.length, CheckPair (-12) (primes200.get p) (primes200.get r) := by decide

theorem finite_pair_small_r {δ : ℤ} {p r : ℕ}
    (d : δ=12 ∨ δ=-12) (hp5 : 5≤ p) (pr : p<r) (hp : p.Prime) (hr : r.Prime)
    (twin : δ=-12 → r-p≠2) (rr : r<200)
    (D : (r:ℤ) ∣ ((r:ℤ)-p)^2*((r:ℤ)-p+1)+δ) : (δ,p,r)∈allowedPairs := by
  obtain ⟨i,hi⟩ := List.get_of_mem (primes200_complete ⟨p,pr.trans rr⟩ hp)
  obtain ⟨j,hj⟩ := List.get_of_mem (primes200_complete ⟨r,rr⟩ hr)
  rcases d with d|d
  · subst δ
    have H := small_pos_cert i j
    rw [hi,hj] at H
    exact H hp5 pr hp hr twin D
  · subst δ
    have H := small_neg_cert i j
    rw [hi,hj] at H
    exact H hp5 pr hp hr twin D

end A056777

-- Proof component: ThreeResidue

namespace A056777

def G1 (p r L x y z : ℤ) : ℤ :=
  (r-p)*r*(x*y*z)-p^2*((r+2)*(x*y+x*z+y*z)+(2*r^2+r)*(x+y+z))-(r-p)*(p^2-L)

def G2 (p r δ L x y z : ℤ) : ℤ :=
  p^2*((r-1)^2*(x*y+x*z+y*z-(x+y+z)+1)^2 -
    x*y*z*(3*(x*y+x*z+y*z)+(2*r^2+2*r-1)*(x+y+z)))+δ*(x*y*z)-L^2

def ResidueAllowed (n a : ℕ) : Prop :=
  (2∣ n → a%2=1) ∧ (3∣ n → a%3≠0)

instance (n a : ℕ) : Decidable (ResidueAllowed n a) :=
  by unfold ResidueAllowed; infer_instance

def ThreeResidueTest (n : ℕ) (p r δ L : ℤ) : Prop :=
  ∀ x y z : Fin n,
    ResidueAllowed n x.val → ResidueAllowed n y.val → ResidueAllowed n z.val →
    G1 p r L x.val y.val z.val % n ≠ 0 ∨ G2 p r δ L x.val y.val z.val % n ≠ 0

instance (n : ℕ) (p r δ L : ℤ) : Decidable (ThreeResidueTest n p r δ L) := by
  unfold ThreeResidueTest
  infer_instance

private theorem residueAllowed_toFin {n : ℕ} [NeZero n] {a : ℤ}
    (h2 : a%2=1) (h3 : a%3≠0) :
    ResidueAllowed n (a:ZMod n).val := by
  constructor
  · intro hn
    have D : (2:ℤ)∣ (n:ℤ) := by exact_mod_cast hn
    have E : (((a:ZMod n).val:ℕ):ℤ)%2=1 := by
      rw [ZMod.val_intCast,Int.emod_emod_of_dvd _ D,h2]
    exact_mod_cast E
  · intro hn v
    have D : (3:ℤ)∣ (n:ℤ) := by exact_mod_cast hn
    have E : (((a:ZMod n).val:ℕ):ℤ)%3=0 := by exact_mod_cast v
    rw [ZMod.val_intCast,Int.emod_emod_of_dvd _ D] at E
    exact h3 E

theorem three_residue_contradiction {n : ℕ} [NeZero n] {p r δ L x y z : ℤ}
    (T : ThreeResidueTest n p r δ L)
    (x2 : x%2=1) (y2 : y%2=1) (z2 : z%2=1)
    (x3 : x%3≠0) (y3 : y%3≠0) (z3 : z%3≠0)
    (F1 : G1 p r L x y z=0) (F2 : G2 p r δ L x y z=0) : False := by
  let a : Fin n := ⟨(x:ZMod n).val,ZMod.val_lt _⟩
  let b : Fin n := ⟨(y:ZMod n).val,ZMod.val_lt _⟩
  let c : Fin n := ⟨(z:ZMod n).val,ZMod.val_lt _⟩
  have H := T a b c (residueAllowed_toFin x2 x3) (residueAllowed_toFin y2 y3) (residueAllowed_toFin z2 z3)
  have aa : (a.val:ZMod n)=(x:ZMod n) := by
    change ((x:ZMod n).val:ZMod n)=(x:ZMod n)
    exact (ZMod.natCast_val (R:=ZMod n) (x:ZMod n)).trans (ZMod.cast_id _ _)
  have bb : (b.val:ZMod n)=(y:ZMod n) := by
    change ((y:ZMod n).val:ZMod n)=(y:ZMod n)
    exact (ZMod.natCast_val (R:=ZMod n) (y:ZMod n)).trans (ZMod.cast_id _ _)
  have cc : (c.val:ZMod n)=(z:ZMod n) := by
    change ((z:ZMod n).val:ZMod n)=(z:ZMod n)
    exact (ZMod.natCast_val (R:=ZMod n) (z:ZMod n)).trans (ZMod.cast_id _ _)
  have f1 : G1 p r L a.val b.val c.val % n=0 := by
    have P := congrArg (fun w : ℤ => (w:ZMod n)) F1
    have Q : (G1 p r L a.val b.val c.val : ZMod n)=0 := by
      simpa only [G1,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Int.cast_zero,Int.cast_natCast,aa,bb,cc] using P
    exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp Q)
  have f2 : G2 p r δ L a.val b.val c.val % n=0 := by
    have P := congrArg (fun w : ℤ => (w:ZMod n)) F2
    have Q : (G2 p r δ L a.val b.val c.val : ZMod n)=0 := by
      simpa only [G2,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Int.cast_zero,Int.cast_natCast,aa,bb,cc] using P
    exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp Q)
  exact H.elim (fun h => h f1) (fun h => h f2)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_19_23_pos : ThreeResidueTest 16 19 23 12 282 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_5_11_pos : ThreeResidueTest 8 5 11 12 8 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_19_47_pos : ThreeResidueTest 16 19 47 12 138 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_67_109_pos : ThreeResidueTest 9 67 109 12 2718 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_109_163_pos : ThreeResidueTest 7 109 163 12 7872 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_83_157_pos : ThreeResidueTest 3 83 157 12 3598 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_67_151_pos : ThreeResidueTest 9 67 151 12 1962 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_13_17_neg : ThreeResidueTest 8 13 17 (-12) 120 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_7_17_neg : ThreeResidueTest 16 7 17 (-12) 18 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_19_31_neg : ThreeResidueTest 9 19 31 (-12) 210 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_47_61_neg : ThreeResidueTest 3 47 61 (-12) 1666 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_53_83_neg : ThreeResidueTest 8 53 83 (-12) 1760 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_11_47_neg : ThreeResidueTest 9 11 47 (-12) 26 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_37_79_neg : ThreeResidueTest 8 37 79 (-12) 624 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_17_61_neg : ThreeResidueTest 3 17 61 (-12) 76 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem res_67_113_neg : ThreeResidueTest 32 67 113 (-12) 2622 := by decide

end A056777

-- Proof component: ThreeSpecial

namespace A056777

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private def specialTest (x y : ℕ) : Prop :=
  let X : ℤ := x
  let Y : ℤ := y
  let U := 1880*X-2401
  let V := 2401*X+218785
  let W := 218785*X+1720
  x.Prime → 5≤ x → x<y → V<U*Y → U*Y^2<2*V*Y+W → ¬ (U*Y-V)∣ (V*Y+W)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private instance (x y : ℕ) : Decidable (specialTest x y) := by
  unfold specialTest
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem specialTest_cert : ∀ x : Fin 21, ∀ y : Fin 69, specialTest x.val y.val := by decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem three_special_impossible {x y z : ℕ} (hx : x.Prime) (x5 : 5≤ x)
    (xy : x<y) (yz : y<z) (F : G1 7 47 6 x y z=0) : False := by
  let X : ℤ := x
  let Y : ℤ := y
  let Z : ℤ := z
  let a := X+Y+Z
  let b := X*Y*Z
  let d := X*Y+X*Z+Y*Z
  let U := 1880*X-2401
  let V := 2401*X+218785
  let W := 218785*X+1720
  have H : 1880*b=2401*d+218785*a+1720 := by
    change G1 7 47 6 X Y Z=0 at F
    unfold G1 at F
    dsimp [a,b,d]
    linear_combination F
  have xI : 5≤ X := by dsimp [X]; exact_mod_cast x5
  have xyI : X<Y := by dsimp [X,Y]; exact_mod_cast xy
  have yzI : Y<Z := by dsimp [Y,Z]; exact_mod_cast yz
  have xp : 0<X := by omega
  have yp : 0<Y := by omega
  have zp : 0<Z := by omega
  have bp : 0<b := by dsimp [b]; positivity
  have A : X^2*a≤3*b := by
    have H1 := mul_le_mul (show X≤ Y by omega) (show X≤ Z by omega) xp.le yp.le
    have H2 := mul_le_mul_of_nonneg_left H1 xp.le
    have H3 := mul_le_mul_of_nonneg_right (show X≤ Z by omega) (show 0≤ X*Y by positivity)
    have H4 := mul_le_mul_of_nonneg_right (show X≤ Y by omega) (show 0≤ X*Z by positivity)
    dsimp [a,b]
    nlinarith only [H2,H3,H4]
  have C : X*d≤3*b := by
    have H1 := mul_le_mul_of_nonneg_right (show X≤ Z by omega) (show 0≤ X*Y by positivity)
    have H2 := mul_le_mul_of_nonneg_right (show X≤ Y by omega) (show 0≤ X*Z by positivity)
    dsimp [d,b]
    nlinarith only [H1,H2]
  have D : 5*X^2≤ b := by
    have H1 := mul_le_mul (show X≤ Y by omega) (show X≤ Z by omega) xp.le yp.le
    have H2 := mul_le_mul_of_nonneg_left H1 xp.le
    have H3 := mul_le_mul_of_nonneg_right xI (show 0≤ X^2 by positivity)
    dsimp [b]; nlinarith only [H2,H3]
  have xbound : X≤20 := by
    have M1 := mul_le_mul_of_nonneg_left C xp.le
    have M2 := congrArg (fun w : ℤ => w*X^2) H
    have M3 : 0≤ b*(7203*X+656699-1880*X^2) := by
      nlinarith only [M1,M2,A,D]
    by_contra! h
    have k : 0≤ X-21 := by omega
    have R : 1880*X^2-7203*X-656699 =
      1880*(X-21)^2+71757*(X-21)+21118 := by ring
    have P : 0<1880*(X-21)^2+71757*(X-21)+21118 := by positivity
    have J := mul_neg_of_pos_of_neg bp (show 7203*X+656699-1880*X^2<0 by linarith only [R,P])
    linarith only [J,M3]
  have Vp : 0<V := by dsimp [V]; positivity
  have Wp : 0<W := by dsimp [W]; positivity
  have Eq : (U*Y-V)*Z=V*Y+W := by
    dsimp [U,V,W,a,b,d] at *
    linear_combination H
  have Ylo : V<U*Y := by
    have H : 0<(U*Y-V)*Z := by rw [Eq]; positivity
    rcases mul_pos_iff.mp H with H|H <;> linarith
  have Ypoly : U*Y^2<2*V*Y+W := by
    have H := mul_lt_mul_of_pos_left yzI (sub_pos.mpr Ylo)
    nlinarith only [H,Eq]
  have Ybound : Y≤68 := by
    by_contra! h
    have g : 0≤ Y-69 := by omega
    have P1 : 0<1880*Y^2-4802*Y-218785 := by
      have E : 1880*Y^2-4802*Y-218785 =
        1880*(Y-69)^2+254638*(Y-69)+8400557 := by ring
      rw [E]; positivity
    have P2 : 0<6999*Y^2-461580*Y-1095645 := by
      have E : 6999*Y^2-461580*Y-1095645 =
        6999*(Y-69)^2+504282*(Y-69)+377574 := by ring
      rw [E]; positivity
    have K := mul_le_mul_of_nonneg_right xI P1.le
    dsimp [U,V,W] at Ypoly
    nlinarith only [K,P2,Ypoly]
  let i : Fin 21 := ⟨x,by omega⟩
  let j : Fin 69 := ⟨y,by omega⟩
  exact specialTest_cert i j hx x5 xy Ylo Ypoly ⟨Z,Eq.symm⟩

end A056777

-- Proof component: ThreeCompleteFast

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 6000000 in
private theorem all_concrete_cases {p r x y z : ℕ} {δ L : ℤ}
    (hx : x.Prime) (hx5 : 5≤ x) (xy : x<y) (yz : y<z)
    (x2 : (x:ℤ)%2=1) (y2 : (y:ℤ)%2=1) (z2 : (z:ℤ)%2=1)
    (x3 : (x:ℤ)%3≠0) (y3 : (y:ℤ)%3≠0) (z3 : (z:ℤ)%3≠0)
    (F : (r:ℤ)*L=(p:ℤ)^2*((p:ℤ)-1)-δ)
    (G₁ : G1 p r L x y z=0) (G₂ : G2 p r δ L x y z=0)
    (Candid : (δ,p,r)∈allowedPairs) : False := by
  simp only [allowedPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at Candid
  rcases Candid with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have LL : L=282 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_19_23_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=8 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_5_11_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=138 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_19_47_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=6 := by norm_num at F; omega
    subst L
    exact three_special_impossible hx hx5 xy yz G₁
  · have LL : L=2718 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_67_109_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=7872 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_109_163_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=3598 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_83_157_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=1962 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_67_151_pos x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=120 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_13_17_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=18 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_7_17_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=210 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_19_31_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=1666 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_47_61_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=1760 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_53_83_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=26 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_11_47_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=624 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_37_79_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=76 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_17_61_neg x2 y2 z2 x3 y3 z3 G₁ G₂
  · have LL : L=2622 := by norm_num at F; omega
    subst L
    exact three_residue_contradiction res_67_113_neg x2 y2 z2 x3 y3 z3 G₁ G₂

set_option maxHeartbeats 3500000 in
theorem square_prime_three_singletons_impossible {p q r x y z : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp5 : 5≤ p) (hr5 : 5≤ r) (hx5 : 5≤ x) (xy : x<y) (yz : y<z)
    (pQ : (p^2).Coprime q) (rX : (r^2).Coprime (x*y*z))
    (xY : x.Coprime y) (xyZ : (x*y).Coprime z)
    (C : (p^2*q).Coprime (r^2*(x*y*z)))
    (W : p^2*q+12=r^2*(x*y*z) ∨ r^2*(x*y*z)+12=p^2*q)
    (T : (p^2*q).totient+r^2*(x*y*z)=(r^2*(x*y*z)).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^2*(x*y*z)=(ArithmeticFunction.sigma 1) (r^2*(x*y*z))+p^2*q) :
    False := by
  obtain ⟨δ,L,Hd,Htwin,pr,bound,dvd,F,K,E⟩ :=
    three_singleton_small_obligation hp hq hr hx hy hz hp5 hr5 hx5 xy yz pQ rX xY xyZ C W T Y
  let k := r-p
  have Kc : (k:ℤ)=(r:ℤ)-p := Nat.cast_sub pr.le
  have pe := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have re := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have ke : Even k := by rw [Nat.even_iff]; dsimp [k]; omega
  obtain ⟨j,hj⟩ := ke
  have KJ : k=2*j := by omega
  have K2 : (2*(j:ℤ))=(r:ℤ)-p := by
    rw [← Kc,KJ]
    push_cast <;> rfl
  have jlo : 1≤ j := by dsimp [k] at KJ; omega
  have Candid : (δ,p,r)∈allowedPairs := by
    rcases bound with H|H
    · exact finite_pair_small_r Hd hp5 pr hp hr (by intro h j; have v := Htwin h; omega) H dvd
    · have jhi : j≤9 := by omega
      rw [← K2] at dvd
      have sm : r<200 ∨ 2*j<18 := Or.inr (by omega)
      rcases Hd with H|H
      · subst δ
        apply fitPSegment0 jlo jhi p r hp5 hp hr (by dsimp [k] at KJ; omega) sm
        push_cast
        exact dvd
      · have hJ : 2≤ j := by have H0 := Htwin H; omega
        subst δ
        apply fitNSegment0 hJ jhi p r hp5 hp hr (by dsimp [k] at KJ; omega) sm
        push_cast
        exact dvd
  have G₁ : G1 p r L x y z=0 := by unfold G1; linear_combination K
  have G₂ : G2 p r δ L x y z=0 := by unfold G2; linear_combination E
  have p2o (v : ℕ) (hV : 5≤ v) (h : v.Prime) : (v:ℤ)%2=1 := by
    exact_mod_cast (Nat.odd_iff.mp (h.odd_of_ne_two (by omega)))
  have p3n (v : ℕ) (hV : 5≤ v) (h : v.Prime) : (v:ℤ)%3≠0 := by
    intro W
    have H : v%3=0 := by exact_mod_cast W
    rcases (Nat.dvd_prime h).mp (Nat.dvd_iff_mod_eq_zero.mpr H) with V|V <;> omega
  have x2 := p2o x hx5 hx
  have y2 := p2o y (by omega) hy
  have z2 := p2o z (by omega) hz
  have x3 := p3n x hx5 hx
  have y3 := p3n y (by omega) hy
  have z3 := p3n z (by omega) hz
  exact all_concrete_cases hx hx5 xy yz x2 y2 z2 x3 y3 z3 F G₁ G₂ Candid

end A056777

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H3 := by
  intro p q m hp hq hop _hoq hpq _hLen hmOdd _hnSq hGap hPhi hSig hCo _hPow _hCommon hShape
  have hNo3 : ¬(3∣ p^2*q ∧ 3∣ m) := by
    rintro ⟨hb,hc⟩
    have hh := Nat.dvd_gcd hb hc
    rw [hCo.gcd_eq_one] at hh
    exact (by decide : ¬(3:ℕ)∣1) hh
  have h3N : ¬3∣ p^2*q := by
    intro hn
    obtain ⟨k,hk⟩ := hn
    apply hNo3
    exact ⟨⟨k,hk⟩, Nat.dvd_iff_mod_eq_zero.mpr (by rcases hGap with h|h <;> omega)⟩
  have h3M : ¬3∣ m := by
    intro hm
    obtain ⟨k,hk⟩ := hm
    apply hNo3
    exact ⟨Nat.dvd_iff_mod_eq_zero.mpr (by rcases hGap with h|h <;> omega),⟨k,hk⟩⟩
  have hp5 : 5≤ p := by
    have hpn : p≠3 := by
      intro he
      subst p
      exact h3N ⟨3*q,by ring⟩
    have := hp.two_le
    have := Nat.odd_iff.mp hop
    omega
  have five (n : ℕ) (hn : n.Prime) (hd : n∣ m) : 5≤ n := by
    have h2 : n≠2 := by
      intro he
      subst n
      exact (Nat.not_even_iff_odd.mpr hmOdd) ((even_iff_two_dvd).2 hd)
    have h3 : n≠3 := fun he => h3M (he ▸ hd)
    have h4 : n≠4 := by intro he; subst n; exact (by decide : ¬Nat.Prime 4) hn
    have := hn.two_le
    omega
  obtain ⟨r,s,t,u,hr,hs,ht,hu,hrs,hrt,hru,hst,hsu,htu,rfl⟩ := hShape
  have hr5 := five r hr ((dvd_pow_self r (by decide : (2:ℕ)≠0)).trans
    ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have pc := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
  have run (x y z : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
      (hxY : x<y) (hyZ : y<z) (hrx : r≠ x) (hry : r≠ y) (hrz : r≠ z)
      (hprod : r^2*(x*y*z)=r^2*s*t*u) : False := by
    have hxd : x∣ r^2*s*t*u := by
      rw [← hprod]
      exact ((dvd_mul_right x y).trans (dvd_mul_right _ z)).trans (dvd_mul_left _ _)
    have hx5 := five x hx hxd
    have hrc : (r^2).Coprime (x*y*z) :=
      ((((Nat.coprime_primes hr hx).2 hrx).mul_right
        ((Nat.coprime_primes hr hy).2 hry)).mul_right ((Nat.coprime_primes hr hz).2 hrz)).pow_left 2
    have hxy := (Nat.coprime_primes hx hy).2 hxY.ne
    have hxyz := ((Nat.coprime_primes hx hz).2 (hxY.trans hyZ).ne).mul_left
      ((Nat.coprime_primes hy hz).2 hyZ.ne)
    exact A056777.square_prime_three_singletons_impossible hp hq hr hx hy hz hp5 hr5 hx5 hxY hyZ
      pc hrc hxy hxyz (by rwa [hprod]) (by rwa [hprod]) (by rwa [hprod]) (by rwa [hprod])
  by_cases hst' : s<t
  · by_cases htu' : t<u
    · exact run s t u hs ht hu hst' htu' hrs hrt hru (by ring)
    · by_cases hsu' : s<u
      · exact run s u t hs hu ht hsu' (by omega) hrs hru hrt (by ring)
      · exact run u s t hu hs ht (by omega) hst' hru hrs hrt (by ring)
  · by_cases hsu' : s<u
    · exact run t s u ht hs hu (by omega) hsu' hrt hrs hru (by ring)
    · by_cases htu' : t<u
      · exact run t u s ht hu hs htu' (by omega) hrt hru hrs (by ring)
      · exact run u t s hu ht hs (by omega) (by omega) hru hrt hrs (by ring)
