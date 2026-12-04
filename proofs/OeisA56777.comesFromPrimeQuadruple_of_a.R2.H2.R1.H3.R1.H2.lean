import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! The two-square, five-factor partner case. -/

-- Proof component: SquaredPair

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 3000000 in
theorem squared_pair_order {p q r s u t L δ : ℤ}
    (hp : 3≤ p) (hq : 3≤ q) (hr : 3≤ r) (hs : 3≤ s) (hu : 3≤ u)
    (d : -12≤δ ∧ δ≤12)
    (M : (r*s)^2*u=p^2*q+δ)
    (F : (r*s)*L=p^2*(p-1)-δ)
    (B : p*t=(r+s-1)*(u-1)+r*s)
    (K : q+2*p+1=((r+s)^2+(r+s)+1)*(u+1)+2*(r*s)*(r+s-1))
    (Q : p+q-1=(r*s)*t) :
    p<r ∧ p<s ∧ (2*p-1)^2<r*s ∧ 0<r*s-p*(r+s-1) ∧ p<u := by
  let a := r+s
  let b := r*s
  let c := b-p*(a-1)
  let X := a^2+a+1
  change b^2*u=p^2*q+δ at M
  change b*L=p^2*(p-1)-δ at F
  change p*t=(a-1)*(u-1)+b at B
  change q+2*p+1=X*(u+1)+2*b*(a-1) at K
  change p+q-1=b*t at Q
  have ap : 6≤ a := by dsimp [a]; omega
  have bp : 0<b := by dsimp [b]; positivity
  have pp : 0<p := by omega
  have qp : 0<q := by omega
  have up : 0<u := by omega
  have xp : 0<X := by dsimp [X]; positivity
  have psq : 9≤ p^2 := by nlinarith only [sq_nonneg (p-3),hp]
  have Lp : 0<L := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos bp.le h
    have P := mul_le_mul psq (show 2≤ p-1 by omega) (by decide : (0:ℤ)≤2) (sq_nonneg p)
    nlinarith only [F,H,P,d.2]
  have J : c*u=p*(b-a+1)-L := by
    have E : b*u=p^2*t-L := by
      have G : b*(b*u-(p^2*t-L))=0 := by linear_combination M+p^2*Q+F
      exact sub_eq_zero.mp ((mul_eq_zero.mp G).resolve_left (ne_of_gt bp))
    dsimp [c]
    linear_combination E+p*B
  have Aux : 3*p*a*u=b*c-b*(a-1)-p*(2*a^2-a+2)+p^2+2*p-(a-1)*L := by
    dsimp [c,X] at *
    linear_combination -p*K+p*Q+b*B+(a-1)*J
  have AG : 4*b≤ a^2 := by dsimp [b,a]; nlinarith only [sq_nonneg (r-s)]
  have cp : 0<c := by
    by_contra! h
    have U : 0<3*p*a*u := by positivity
    have H := mul_nonpos_of_nonneg_of_nonpos bp.le h
    have N1 := mul_nonneg bp.le (show 0≤ a-1 by omega)
    have N2 := mul_nonneg (show 0≤ a-1 by omega) Lp.le
    have G : 0<p*(p-(2*a^2-a)) := by nlinarith only [U,H,N1,N2,Aux]
    have pLarge : 2*a^2-a<p := by
      rcases mul_pos_iff.mp G with H|H <;> linarith
    have pLarge' : a^2<p := by
      have W := mul_nonneg (show 0≤ a by omega) (show 0≤ a-1 by omega)
      nlinarith only [W,pLarge]
    have M0 : (p^2-4)*q≤ b^2*u := by nlinarith only [M,d.1,hq]
    have K1 : X*u<(2*p+2)*q := by
      have N := mul_nonneg bp.le (show 0≤ a-1 by omega)
      have O := mul_nonneg (show 0≤2*p+1 by omega) (show 0≤ q-1 by omega)
      nlinarith only [K,N,O,xp]
    have C1 := mul_le_mul_of_nonneg_left M0 xp.le
    have C2 := mul_lt_mul_of_pos_left K1 (show 0<b^2 by positivity)
    have D1 : X*(p^2-4)<b^2*(2*p+2) := by
      have D : 0<q*(b^2*(2*p+2)-X*(p^2-4)) := by nlinarith only [C1,C2]
      rcases mul_pos_iff.mp D with H|H <;> linarith
    have B2 : 16*b^2≤ a^4 := by
      have N := mul_nonneg (sub_nonneg.mpr AG) (show 0≤ a^2+4*b by positivity)
      nlinarith only [N]
    have B3 : a^4<p*X := by
      have N := mul_lt_mul_of_pos_right pLarge' (show 0<a^2 by positivity)
      have U := mul_pos pp (show 0<a+1 by omega)
      dsimp [X]; nlinarith only [N,U]
    have G := mul_lt_mul_of_pos_right (B2.trans_lt B3) (show 0<2*p+2 by omega)
    have W := mul_lt_mul_of_pos_left D1 (by decide : (0:ℤ)<16)
    have impossible : 0<X*(p*(2*p+2)-16*(p^2-4)) := by nlinarith only [G,W]
    have H := mul_nonneg (show 0≤ p-3 by omega) (show 0≤14*p+40 by omega)
    have bad : p*(2*p+2)-16*(p^2-4)≤0 := by nlinarith only [H]
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos xp.le bad)) impossible
  have pr : p<r := by
    by_contra! H
    have V := mul_le_mul_of_nonneg_right H (show 0≤ s by omega)
    have W := mul_nonneg pp.le (show 0≤ r-1 by omega)
    dsimp [c,a,b] at cp
    nlinarith only [cp,V,W]
  have ps : p<s := by
    by_contra! H
    have V := mul_le_mul_of_nonneg_left H (show 0≤ r by omega)
    have W := mul_nonneg pp.le (show 0≤ s-1 by omega)
    dsimp [c,a,b] at cp
    nlinarith only [cp,V,W]
  have a2 : 4*p-1≤ a := by
    by_contra! h
    have N := mul_nonpos_of_nonneg_of_nonpos (show 0≤ a by omega) (show a-4*p+2≤0 by omega)
    have J : 2*p<a := by dsimp [a]; omega
    dsimp [c] at cp
    nlinarith only [cp,AG,N,J]
  have N := mul_le_mul_of_nonneg_left (show 4*p-2≤ a-1 by omega) pp.le
  dsimp [c] at cp
  have Bb : (2*p-1)^2<b := by nlinarith only [cp,N,hp]
  have Llt : L<p := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h bp.le
    have M1 : p^2+4<b := by
      have W := mul_nonneg (show 0≤ p-3 by omega) (show 0≤3*p+5 by omega)
      nlinarith only [Bb,W]
    have K := mul_lt_mul_of_pos_right M1 pp
    nlinarith only [H,K,F,d.1,hp]
  have Cu : 0<c*(u-p) := by
    have P := mul_le_mul (show 1≤ p-1 by omega) (show 1≤ a-1 by omega)
      (by decide : (0:ℤ)≤1) (show 0≤ p-1 by omega)
    have G := mul_le_mul_of_nonneg_left P pp.le
    have U : c*(u-p)=p*(p-1)*(a-1)-L := by
      dsimp [c]; linear_combination J
    nlinarith only [U,G,Llt]
  refine ⟨pr,ps,Bb,cp,?_⟩
  rcases mul_pos_iff.mp Cu with H|H <;> linarith


set_option maxHeartbeats 3000000 in
theorem squared_pair_reverse_impossible {p r s : ℕ}
    (hp3 : 3≤ p) (hpodd : Odd p) (hr : r.Prime) (hs : s.Prime)
    (hrs : r.Coprime s) (pr : p<r) (ps : p<s)
    (cp : (p:ℤ)*((r:ℤ)+s-1)<(r:ℤ)*s)
    (D : (r:ℤ)*s ∣ (p:ℤ)^2*((p:ℤ)-1)+12) : False := by
  let z := p*p-3*p+6
  have pm : 3*p≤ p*p := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right p hp3
  have zI : (z:ℤ)=(p:ℤ)^2-3*p+6 := by
    unfold z
    push_cast [Nat.cast_sub pm]
    ring
  have N : r*s ∣ (p+2)*z := by
    have H : ((p:ℤ)+2)*(z:ℤ)=(p:ℤ)^2*((p:ℤ)-1)+12 := by rw [zI]; ring
    rw [← H] at D
    exact_mod_cast D
  have zpos : 0<z := by dsimp [z]; omega
  have zp : z < p*p := by dsimp [z]; omega
  have r2 : p+2≤ r := by
    have O := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    have O' := Nat.odd_iff.mp hpodd
    omega
  have s2 : p+2≤ s := by
    have O := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega))
    have O' := Nat.odd_iff.mp hpodd
    omega
  have nz : 2∣ z := by
    have O := Nat.odd_iff.mp hpodd
    rw [Nat.dvd_iff_mod_eq_zero]
    have H1 : p*p%2=1 := by rw [Nat.mul_mod, O]
    have H2 : (3*p)%2=1 := by rw [Nat.mul_mod,O]
    dsimp [z]
    omega
  have alt (x : ℕ) (H : x.Prime) (K : p+2≤ x) (dv : x∣ (p+2)*z) : x=p+2 ∨ x∣ z := by
    rcases H.dvd_mul.mp dv with J|J
    · exact Or.inl (le_antisymm (Nat.le_of_dvd (by omega) J) K)
    · exact Or.inr J
  have AR := alt r hr r2 ((dvd_mul_right r s).trans N)
  have AS := alt s hs s2 ((dvd_mul_left s r).trans N)
  have final (x y : ℕ) (Y : y.Prime) (yP : p<y) (eq : x=p+2)
      (hd : y∣ z) (K : (p:ℤ)*((x:ℤ)+y-1)<(x:ℤ)*y) : False := by
    have C : Nat.Coprime 2 y := ((Nat.coprime_primes Nat.prime_two Y).mpr (by omega))
    have B := Nat.le_of_dvd zpos (C.mul_dvd_of_dvd_of_dvd nz hd)
    have BI : 2*(y:ℤ)≤ (z:ℤ) := by exact_mod_cast B
    subst x
    push_cast at K
    have P : (0:ℤ)≤ p := Nat.cast_nonneg p
    have P3 : (3:ℤ)≤ p := by exact_mod_cast hp3
    nlinarith only [K,BI,zI,P,P3]
  rcases AR with AR|AR
  · have sneq : s≠ p+2 := by
      intro eq
      have W : r=s := AR.trans eq.symm
      rw [← W] at hrs
      exact hr.ne_one (by simpa using hrs)
    exact final r s hs ps AR (AS.resolve_left sneq) cp
  · rcases AS with AS|AS
    · exact final s r hr pr AS AR (by convert cp using 1 <;> ring)
    · have lo := Nat.le_of_dvd zpos (hrs.mul_dvd_of_dvd_of_dvd AR AS)
      have hi := Nat.mul_le_mul (show p≤ r by omega) (show p≤ s by omega)
      omega


set_option maxHeartbeats 3000000 in
theorem square_prime_squared_pair_orientation {p q r s u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp3 : 3≤ p) (hq3 : 3≤ q) (hr3 : 3≤ r) (hs3 : 3≤ s) (hu3 : 3≤ u)
    (pQ : (p^2).Coprime q) (rS : (r^2).Coprime (s^2)) (rsU : (r^2*s^2).Coprime u)
    (C : (p^2*q).Coprime (r^2*s^2*u))
    (W : p^2*q+12=r^2*s^2*u ∨ r^2*s^2*u+12=p^2*q)
    (T : (p^2*q).totient+r^2*s^2*u=(r^2*s^2*u).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^2*s^2*u=(ArithmeticFunction.sigma 1) (r^2*s^2*u)+p^2*q) :
    p<r ∧ p<s ∧ p<u ∧ (2*p-1)^2<r*s ∧ p^2*q+12=r^2*s^2*u := by
  let M := r^2*s^2*u
  let N := p^2*q
  let a := (r:ℤ)+s
  let b := (r:ℤ)*s
  have PM : (M:ℤ)=b^2*u := by unfold M b; push_cast; ring
  have PN : (N:ℤ)=(p:ℤ)^2*q := by rfl
  have Dm : (M:ℤ)-(M.totient:ℤ)=b*((a-1)*((u:ℤ)-1)+b) := by
    unfold M a b
    rw [Nat.totient_mul rsU,Nat.totient_mul rS,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime_pow hs (by decide),Nat.totient_prime hu]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Km : (M.totient:ℤ)+((ArithmeticFunction.sigma 1) M:ℤ)-2*(M:ℤ)=(a^2+a+1)*((u:ℤ)+1)+2*b*(a-1) := by
    unfold M a b
    rw [Nat.totient_mul rsU,Nat.totient_mul rS,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime_pow hs (by decide),Nat.totient_prime hu,
      isMultiplicative_sigma.map_mul_of_coprime rsU,isMultiplicative_sigma.map_mul_of_coprime rS,
      sigma_one_apply_prime_pow (i:=2) hr, sigma_one_apply_prime_pow (i:=2) hs,
      ← pow_one u, sigma_one_apply_prime_pow hu]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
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
  have D0 : (p:ℤ)*((p:ℤ)+q-1)=b*((a-1)*((u:ℤ)-1)+b) := by linear_combination -Dn+Dm-Ti
  have K0 : (q:ℤ)+2*(p:ℤ)+1=(a^2+a+1)*((u:ℤ)+1)+2*b*(a-1) :=
    by linear_combination -Kn+Km+Ti+Yi
  have dp : p∣ N := by unfold N; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have db : r*s∣ M := by
    unfold M
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))) _
  have C0 : (r*s).Coprime p := ((C.of_dvd_left dp).of_dvd_right db).symm
  have isC : IsCoprime b (p:ℤ) := by
    have H := C0.isCoprime
    push_cast at H
    exact H
  have E : b ∣ (p:ℤ)*((p:ℤ)+q-1) := by rw [D0]; exact dvd_mul_right _ _
  obtain ⟨t,QT⟩ := isC.dvd_of_dvd_mul_left E
  have bp : 0<b := by dsimp [b]; positivity
  have D1 : (p:ℤ)*t=(a-1)*((u:ℤ)-1)+b := by
    have H : b*((p:ℤ)*t-((a-1)*((u:ℤ)-1)+b))=0 := by linear_combination D0-(p:ℤ)*QT
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt bp))
  let δ := (M:ℤ)-(N:ℤ)
  have bd : -12≤δ ∧ δ≤12 := by
    rcases W with H|H
    · have HI : (N:ℤ)+12=M := by exact_mod_cast H
      dsimp [δ]; omega
    · have HI : (M:ℤ)+12=N := by exact_mod_cast H
      dsimp [δ]; omega
  have MA : b^2*u=(p:ℤ)^2*q+δ := by dsimp [δ]; linarith only [PM,PN]
  let L := (p:ℤ)^2*t-b*u
  have FL : b*L=(p:ℤ)^2*((p:ℤ)-1)-δ := by dsimp [L]; linear_combination -(p:ℤ)^2*QT-MA
  obtain ⟨pr,ps,B,Cp,pu⟩ := squared_pair_order
    (by exact_mod_cast hp3) (by exact_mod_cast hq3) (by exact_mod_cast hr3)
    (by exact_mod_cast hs3) (by exact_mod_cast hu3) bd MA FL D1 K0 QT
  refine ⟨by exact_mod_cast pr,by exact_mod_cast ps,by exact_mod_cast pu,?_,?_⟩
  · have nt : 1≤2*p := by omega
    exact_mod_cast (show (((2*p-1:ℕ):ℤ)^2) < ((r*s:ℕ):ℤ) by
      push_cast [Nat.cast_sub nt]
      exact B)
  · rcases W with H|H
    · exact H
    · exfalso
      have E : (M:ℤ)+12=N := by exact_mod_cast H
      have dm : δ=(-12:ℤ) := by dsimp [δ]; omega
      have Z : (r:ℤ)*s ∣ (p:ℤ)^2*((p:ℤ)-1)+12 :=
        ⟨L,by rw [dm] at FL; linarith only [FL]⟩
      have RSC : r.Coprime s := (rS.of_dvd_left (dvd_pow_self _ (by decide))).of_dvd_right
        (dvd_pow_self _ (by decide))
      exact squared_pair_reverse_impossible hp3 (hp.odd_of_ne_two (by omega))
        hr hs RSC (by exact_mod_cast pr) (by exact_mod_cast ps) (by omega) Z

end A056777

-- Proof component: SquaredPositive

namespace A056777

set_option maxHeartbeats 3000000 in
theorem squared_pair_positive_small_square {p q r s u t L : ℤ}
    (hp : 3≤ p) (hr : 3≤ r) (hs : 3≤ s) (pu : p<u)
    (pm : p%2=1) (bm : (r*s)%2=1) (p12 : p^2%12=1)
    (cp : 0<r*s-p*(r+s-1)) (Bb : (2*p-1)^2<r*s)
    (M : (r*s)^2*u=p^2*q+12)
    (F : (r*s)*L=p^2*(p-1)-12)
    (D : p*t=(r+s-1)*(u-1)+r*s)
    (K : q+2*p+1=((r+s)^2+(r+s)+1)*(u+1)+2*(r*s)*(r+s-1))
    (Q : p+q-1=(r*s)*t) :
    0<L ∧ L<p ∧ L^2=12*u := by
  let a := r+s
  let b := r*s
  let B := b-a+1
  let c := b-p*(a-1)
  let e := B^2-3*a*u*(u+a-1)
  change 0<c at cp
  change (2*p-1)^2<b at Bb
  change b%2=1 at bm
  change b^2*u=p^2*q+12 at M
  change b*L=p^2*(p-1)-12 at F
  change p*t=(a-1)*(u-1)+b at D
  change q+2*p+1=(a^2+a+1)*(u+1)+2*b*(a-1) at K
  change p+q-1=b*t at Q
  have pp : 0<p := by omega
  have up : 0<u := by omega
  have a6 : 6≤ a := by dsimp [a]; omega
  have bp : 0<b := by dsimp [b]; positivity
  have P2 : 9≤ p^2 := by nlinarith only [sq_nonneg (p-3),hp]
  have Lpos : 0<L := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos bp.le h
    have G := mul_le_mul P2 (show 2≤ p-1 by omega) (by decide : (0:ℤ)≤2) (sq_nonneg p)
    nlinarith only [F,H,G]
  have L2m : L%2=0 := by
    have H : (b*L)%2=0 := by
      rw [F, Int.sub_emod, Int.mul_emod (p^2), show (p-1)%2=0 by omega]
      norm_num
    rwa [Int.mul_emod,bm,one_mul,Int.emod_emod] at H
  have G : b*u=p^2*t-L := by
    have H : b*(b*u-(p^2*t-L))=0 := by linear_combination M+p^2*Q+F
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt bp))
  have J : c*u=p*B-L := by
    dsimp [c,B]
    linear_combination G+p*D
  have Dsq : (p*((a-1)*u+B))^2 = (b*u+L)^2 := by
    congr 1
    dsimp [B]
    linear_combination -p*D-G
  have E : p^2*e+12*u=L^2 := by
    dsimp [e,B] at *
    linear_combination Dsq+p^2*u*K+u*M+2*u*F
  have Bp : 0<B := by
    have p0 := mul_pos (show 0<r-1 by omega) (show 0<s-1 by omega)
    dsimp [a,b,B]; nlinarith only [p0]
  have T : 3*a*u^2<b^2 := by
    have H := mul_pos (show 0<b-B by dsimp [B]; omega) (show 0<b+B by omega)
    have H1 := mul_pos (show 0<p^2 by positivity) H
    have H2 : 12<3*p^2*a*(a-1) := by
      have A := mul_le_mul P2 a6 (by decide : (0:ℤ)≤6) (sq_nonneg p)
      have V := mul_le_mul A (show 5≤ a-1 by omega)
        (by decide : (0:ℤ)≤5) (show 0≤ p^2*a by positivity)
      nlinarith only [V]
    have H3 := mul_pos (sub_pos.mpr H2) up
    have H4 : 0<p^2*(b^2-3*a*u^2) := by dsimp [e] at E; nlinarith only [H1,H3,E,sq_nonneg L]
    rcases mul_pos_iff.mp H4 with H|H <;> nlinarith only [H.1,H.2,P2]
  have Llt : L<p := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h bp.le
    have g := mul_nonneg (show 0≤ p-1 by omega) (show 0≤3*p-1 by omega)
    have V : p^2<b := by nlinarith only [g,Bb]
    have U := mul_lt_mul_of_pos_right V pp
    nlinarith only [H,U,F,P2]
  have U : 3*u<2*p^2 := by
    by_contra! h
    have Ltwo : 2≤ L := by omega
    have bU : 2*b<p^3 := by
      have W := mul_le_mul_of_nonneg_left Ltwo bp.le
      nlinarith only [W,F,P2]
    have Pu : 2*p≤ u := by
      have I := mul_nonneg (show 0≤ p-3 by omega) pp.le
      nlinarith only [I,h]
    have cj : 2*c<b := by
      have R := mul_le_mul_of_nonneg_left Pu cp.le
      have S := mul_pos pp (show 0<b-B by dsimp [B]; omega)
      have V : 0<p*(b-2*c) := by nlinarith only [R,S,J,Lpos]
      rcases mul_pos_iff.mp V with H|H <;> linarith
    have aL : b<2*p*a := by
      dsimp [c] at cj
      linarith only [cj,pp]
    have sQ : 4*p^4≤9*u^2 := by
      have H := mul_nonneg (sub_nonneg.mpr h) (show 0<3*u+2*p^2 by positivity).le
      nlinarith only [H]
    have A := mul_le_mul_of_nonneg_left sQ (show 0≤ a by omega)
    have V := mul_lt_mul_of_pos_right aL (show 0<2*p^3 by positivity)
    have W : 0<b*(3*b-2*p^3) := by nlinarith only [A,V,T]
    have W' : 0<3*b-2*p^3 := by
      rcases mul_pos_iff.mp W with H|H <;> linarith
    nlinarith only [W',bU,(show 0<p^3 by positivity)]
  let j := -e
  have Eq : 12*u=L^2+p^2*j := by dsimp [j]; linarith only [E]
  have jLo : 0≤ j := by
    by_contra! h
    have R := mul_le_mul_of_nonneg_left (show j≤ -1 by omega) (show 0≤ p^2 by positivity)
    have H := mul_pos (sub_pos.mpr Llt) (show 0<p+L by omega)
    nlinarith only [R,H,Eq,up]
  have jHi : j<8 := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h (show 0≤ p^2 by positivity)
    nlinarith only [H,Eq,U,sq_nonneg L]
  have M12 : (L^2+p^2*j)%12=0 := by rw [←Eq]; omega
  rw [Int.add_emod, Int.mul_emod (p^2),p12,one_mul,Int.emod_emod] at M12
  have Alt : L%12=0 ∨ L%12=2 ∨ L%12=4 ∨ L%12=6 ∨ L%12=8 ∨ L%12=10 := by omega
  have L12 : L^2%12=0 ∨ L^2%12=4 := by
    rw [pow_two,Int.mul_emod]
    rcases Alt with v|v|v|v|v|v <;> rw [v] <;> decide
  have j0 : j=0 := by rcases L12 with v|v <;> rw [v] at M12 <;> omega
  refine ⟨Lpos,Llt,?_⟩
  rw [j0,mul_zero,add_zero] at Eq
  exact Eq.symm

end A056777

-- Proof component: SquaredComplete

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 3000000 in
theorem square_prime_squared_pair_impossible {p q r s u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp3 : 3≤ p) (hq3 : 3≤ q) (hr3 : 3≤ r) (hs3 : 3≤ s) (hu3 : 3≤ u)
    (pQ : (p^2).Coprime q) (rS : (r^2).Coprime (s^2)) (rsU : (r^2*s^2).Coprime u)
    (C : (p^2*q).Coprime (r^2*s^2*u))
    (W : p^2*q+12=r^2*s^2*u ∨ r^2*s^2*u+12=p^2*q)
    (T : (p^2*q).totient+r^2*s^2*u=(r^2*s^2*u).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^2*s^2*u=(ArithmeticFunction.sigma 1) (r^2*s^2*u)+p^2*q) :
    False := by
  let M := r^2*s^2*u
  let N := p^2*q
  let a := (r:ℤ)+s
  let b := (r:ℤ)*s
  have PM : (M:ℤ)=b^2*u := by unfold M b; push_cast; ring
  have PN : (N:ℤ)=(p:ℤ)^2*q := by rfl
  have Dm : (M:ℤ)-(M.totient:ℤ)=b*((a-1)*((u:ℤ)-1)+b) := by
    unfold M a b
    rw [Nat.totient_mul rsU,Nat.totient_mul rS,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime_pow hs (by decide),Nat.totient_prime hu]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Km : (M.totient:ℤ)+((ArithmeticFunction.sigma 1) M:ℤ)-2*(M:ℤ)=(a^2+a+1)*((u:ℤ)+1)+2*b*(a-1) := by
    unfold M a b
    rw [Nat.totient_mul rsU,Nat.totient_mul rS,Nat.totient_prime_pow hr (by decide),
      Nat.totient_prime_pow hs (by decide),Nat.totient_prime hu,
      isMultiplicative_sigma.map_mul_of_coprime rsU,isMultiplicative_sigma.map_mul_of_coprime rS,
      sigma_one_apply_prime_pow (i:=2) hr, sigma_one_apply_prime_pow (i:=2) hs,
      ← pow_one u, sigma_one_apply_prime_pow hu]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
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
  have D0 : (p:ℤ)*((p:ℤ)+q-1)=b*((a-1)*((u:ℤ)-1)+b) := by linear_combination -Dn+Dm-Ti
  have K0 : (q:ℤ)+2*(p:ℤ)+1=(a^2+a+1)*((u:ℤ)+1)+2*b*(a-1) :=
    by linear_combination -Kn+Km+Ti+Yi
  have dp : p∣ N := by unfold N; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have db : r*s∣ M := by
    unfold M
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))) _
  have C0 : (r*s).Coprime p := ((C.of_dvd_left dp).of_dvd_right db).symm
  have isC : IsCoprime b (p:ℤ) := by
    have H := C0.isCoprime
    push_cast at H
    exact H
  have E : b ∣ (p:ℤ)*((p:ℤ)+q-1) := by rw [D0]; exact dvd_mul_right _ _
  obtain ⟨t,QT⟩ := isC.dvd_of_dvd_mul_left E
  have bp : 0<b := by dsimp [b]; positivity
  have D1 : (p:ℤ)*t=(a-1)*((u:ℤ)-1)+b := by
    have H : b*((p:ℤ)*t-((a-1)*((u:ℤ)-1)+b))=0 := by linear_combination D0-(p:ℤ)*QT
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt bp))
  let δ := (M:ℤ)-(N:ℤ)
  have bd : -12≤δ ∧ δ≤12 := by
    rcases W with H|H
    · have HI : (N:ℤ)+12=M := by exact_mod_cast H
      dsimp [δ]; omega
    · have HI : (M:ℤ)+12=N := by exact_mod_cast H
      dsimp [δ]; omega
  have MA : b^2*u=(p:ℤ)^2*q+δ := by dsimp [δ]; linarith only [PM,PN]
  let L := (p:ℤ)^2*t-b*u
  have FL : b*L=(p:ℤ)^2*((p:ℤ)-1)-δ := by dsimp [L]; linear_combination -(p:ℤ)^2*QT-MA
  obtain ⟨pr,ps,B,Cp,pu⟩ := squared_pair_order
    (by exact_mod_cast hp3) (by exact_mod_cast hq3) (by exact_mod_cast hr3)
    (by exact_mod_cast hs3) (by exact_mod_cast hu3) bd MA FL D1 K0 QT
  obtain ⟨_,_,_,_,dir⟩ :=
    square_prime_squared_pair_orientation hp hq hr hs hu hp3 hq3 hr3 hs3 hu3 pQ rS rsU C W T Y
  have Eplus : (N:ℤ)+12=M := by exact_mod_cast dir
  have de : δ=12 := by dsimp [δ]; omega
  rw [de] at MA FL
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have so := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega))
  have p5 : 5≤ p := by
    by_contra! h
    have pe : (p:ℤ)=3 := by omega
    rw [pe] at B FL
    norm_num at B FL
    have Lp : 0<L := by
      by_contra! h
      have H := mul_nonpos_of_nonneg_of_nonpos bp.le h
      linarith only [H,FL]
    have K := mul_le_mul_of_nonneg_left (show 1≤ L by omega) bp.le
    linarith only [K,B,FL]
  have np3 : p%3≠0 := by
    intro H
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr H) with V|V <;> omega
  have opt : p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11 := by omega
  have p12n : p^2%12=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases opt with o|o|o|o <;> rw [o]
  have p12 : (p:ℤ)^2%12=1 := by exact_mod_cast p12n
  have bo : (r*s)%2=1 := by rw [Nat.mul_mod,ro,so]
  obtain ⟨Lpos,Lp,Lsq⟩ := squared_pair_positive_small_square
    (by exact_mod_cast hp3) (by exact_mod_cast hr3) (by exact_mod_cast hs3) pu
    (by exact_mod_cast po) (by exact_mod_cast bo) p12 Cp B MA FL D1 K0 QT
  have dvdI : (u:ℤ) ∣ L^2 := ⟨12,by linarith only [Lsq]⟩
  have Lcast : ((L.toNat:ℕ):ℤ)=L := Int.toNat_of_nonneg Lpos.le
  have dvdN : u∣ L.toNat^2 := by
    exact_mod_cast (show (u:ℤ) ∣ ((L.toNat:ℕ):ℤ)^2 by rwa [Lcast])
  have L0N : 0<L.toNat := by omega
  have X := Nat.le_of_dvd L0N (hu.dvd_of_dvd_pow dvdN)
  omega

end A056777

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H2 := by
  intro p q m hp hq hop hoq hpq _hLen hmOdd _hnSq hGap hPhi hSig hCo _hPow _hCommon hShape
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,rfl⟩ := hShape
  have hOddLower (n : ℕ) (hn : n.Prime) (ho : Odd n) : 3≤ n := by
    have := hn.two_le
    have := Nat.odd_iff.mp ho
    omega
  have hRR : Odd (r*r) := by simpa only [pow_two] using (Nat.odd_mul.mp (Nat.odd_mul.mp hmOdd).1).1
  have hSS : Odd (s*s) := by simpa only [pow_two] using (Nat.odd_mul.mp (Nat.odd_mul.mp hmOdd).1).2
  have hR : Odd r := (Nat.odd_mul.mp hRR).1
  have hS : Odd s := (Nat.odd_mul.mp hSS).1
  have hT : Odd t := (Nat.odd_mul.mp hmOdd).2
  have pc := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
  have rc := ((Nat.coprime_primes hr hs).2 hrs).pow 2 2
  have rtc := (((Nat.coprime_primes hr ht).2 hrt).pow_left 2).mul_left
    (((Nat.coprime_primes hs ht).2 hst).pow_left 2)
  exact A056777.square_prime_squared_pair_impossible hp hq hr hs ht
    (hOddLower p hp hop) (hOddLower q hq hoq) (hOddLower r hr hR)
    (hOddLower s hs hS) (hOddLower t ht hT) pc rc rtc hCo hGap hPhi hSig
