import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-!
Independent cross-moment gcd reduction for A056777.
Credit: @para1lel, PR #355576, for the preceding repeat/residue restrictions;
related @eruannaarte PR #400643 treats the same large two-square shape.
No priority claim for the overlapping shape and prime-size assumptions.
This file derives seven simultaneous coprimality and divisibility conditions
from the exact totient and divisor-sum shifts, including the opposite-sign
carrier conditions and an exact mixed quartic divisor. It uses no numerical
search and imports only the accepted parent statement. H1 and H2 remain
open; this is not a solution of the original conjecture.
Source: https://oeis.org/A056777
-/
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction
namespace Pair78
private theorem odd_quad162 {x:ℕ}(h:Odd x):Odd (x^2+x+1):=by
  have H:=Nat.odd_iff.mp h
  apply Nat.odd_iff.mpr
  simp [Nat.add_mod,Nat.pow_mod,H]


end Pair78
namespace Pair78

-- Both signs of the shift are retained. The second gcd would be missed
-- by comparing only the two actual multiplicative moments.
private theorem gcd_shift172 {A F X s c : ℕ} (hs : 1 ≤ s)
    (h : F*(s-1)=A*X+c) (hC : s.Coprime A) :
    A.gcd F ∣ c ∧ A.gcd (F+c) ∣ c := by
  constructor
  · let g := A.gcd F
    have H : g ∣ A*X := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have J : g ∣ F*(s-1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [h] at J
    simpa using Nat.dvd_sub J H
  · let g := A.gcd (F+c)
    have hG : g ∣ A := Nat.gcd_dvd_left _ _
    have hD : g ∣ F+c := Nat.gcd_dvd_right _ _
    have hId : F*s=A*X+(F+c) := by
      have E : s-1+1=s := by omega
      nlinarith only [h, congrArg (fun z : ℕ => F*z) E]
    have hMul : g ∣ F*s := by rw [hId]; exact Nat.dvd_add (dvd_mul_of_dvd_left hG _) hD
    have hCop : g.Coprime s := (Nat.Coprime.coprime_dvd_right hG hC).symm
    have hF : g ∣ F := hCop.dvd_of_dvd_mul_right hMul
    exact (by simpa using Nat.dvd_sub hD hF)

private theorem gcd_sigma_shift172 {G D Y s : ℕ} (hD : 4 ≤ D)
    (h : D*(s+1)=G*Y+4) (hC : s.Coprime G) :
    G.gcd D ∣ 4 ∧ G.gcd (D-4) ∣ 4 := by
  constructor
  · let g := G.gcd D
    have H : g ∣ G*Y := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have J : g ∣ D*(s+1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [h] at J
    simpa using Nat.dvd_sub J H
  · let g := G.gcd (D-4)
    have hG : g ∣ G := Nat.gcd_dvd_left _ _
    have hDif : g ∣ D-4 := Nat.gcd_dvd_right _ _
    have hId : D*s+(D-4)=G*Y := by rw [mul_add,mul_one] at h; omega
    have hMul : g ∣ D*s := by
      have J : g ∣ D*s+(D-4) := by rw [hId]; exact dvd_mul_of_dvd_left hG _
      simpa using Nat.dvd_sub J hDif
    have hCop : g.Coprime s := (Nat.Coprime.coprime_dvd_right hG hC).symm
    have hF : g ∣ D := hCop.dvd_of_dvd_mul_right hMul
    have I : D-(D-4)=4 := by omega
    have J:g∣D-(D-4):=Nat.dvd_sub hF hDif
    simpa only[I] using J

private theorem gcd_two172 {A F : ℕ} (hA:2∣A) (hF:F%12=2)
    (hG:A.gcd F∣12) : A.gcd F=2 := by
  have H : A.gcd F ∣ F % 12 := (Nat.dvd_mod_iff hG).2 (Nat.gcd_dvd_right _ _)
  rw [hF] at H
  apply Nat.dvd_antisymm H
  exact Nat.dvd_gcd hA (by omega)

private theorem odd_gcd_one172 {A F : ℕ} (hA:Odd A) (hG:A.gcd F∣4) :
    A.gcd F=1 := by
  have hOdd : Odd (A.gcd F) := hA.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have J := Nat.odd_iff.mp hOdd
  have H := Nat.le_of_dvd (by decide : 0 < (4:ℕ)) hG
  have hPos : 0 < A.gcd F := by omega
  have hCases : A.gcd F=1 ∨ A.gcd F=3 := by omega
  rcases hCases with h|h
  · exact h
  · rw[h] at hG; norm_num at hG

private theorem prime_coprime_small172 {s n:ℕ}(hs:s.Prime)(hn:0<n)(h:n<s):s.Coprime n :=
  hs.coprime_iff_not_dvd.mpr (fun D => (not_le_of_gt h) (Nat.le_of_dvd hn D))

/-- The two factor carriers cannot simultaneously divide the shifted
upper moments. These are exact infinite-family gcd exclusions, not a
finite trial division. -/
theorem moment_cross_gcd172 {u r s p q m : ℕ}
    (hr:r.Prime)(hs:s.Prime)(hrs:r≠s)(hp:p.Prime)(hq:q.Prime)(hpq:p≠q)
    (hR:4096≤r)(hr12:r%12=11)(hrp:r<p)(hpq':p<q)
    (hOddP:Odd p)(hOddQ:Odd q)(hcp:p.Coprime m)(hcq:q.Coprime m)
    (hU:u=p^2*q^2*m)(hAB:u+6=r^2*s)
    (hAW:((p-1)*(q-1)).Coprime (p*q))(hAM:((p-1)*(q-1)).Coprime m)
    (hGW:((p^2+p+1)*(q^2+q+1)).Coprime (p*q))
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4)
    (hS:2*(p*q)^2*r^2<s) :
    let A := (p-1)*(q-1)
    let F := r*(r-1)
    let G := (p^2+p+1)*(q^2+q+1)
    let D := r^2+r+1
    A.gcd F=2 ∧ A.gcd (F+12)=2 ∧
    G.Coprime D ∧ G.Coprime (D-4) ∧
    A.gcd G ∣ r^4+4*r^2+7*r+6 ∧
    A.gcd (r^2*(r-1)+6*r+6)=2 ∧
    G.gcd (r^4+r^3+3*r^2+6*r+6)=G.gcd m := by
  dsimp only
  let A:ℕ := (p-1)*(q-1)
  let F:ℕ := r*(r-1)
  let G:ℕ := (p^2+p+1)*(q^2+q+1)
  let D:ℕ := r^2+r+1
  have hP0:u.totient=p*(p-1)*q*(q-1)*m.totient:=by
    have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
    have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0<2),Nat.totient_prime_pow hq (by decide:0<2)]
    ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hPhi,hAB,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0<2),Nat.totient_prime hs,pow_one]
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hS1 (t:ℕ)(ht:t.Prime):σ 1 t=t+1:=by
    simpa[Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) ht)
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hSig,hAB,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hS0 r hr,hS1 s hs]
  have hSgen:σ 1 u=G*σ 1 m:=by
    have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
    have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq]
  have hP:F*(s-1)=A*(p*q*m.totient)+12:=by
    dsimp[A,F]
    nlinarith only[hP0,hPhiN]
  have hSigma:D*(s+1)=G*σ 1 m+4:=by
    dsimp[D] at *
    nlinarith only[hSigN,hSgen]
  have hAl:A≤p*q:=Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hG1:(p^2+p+1) ≤ 2*p^2 := by have H:=hp.two_le; nlinarith only[H, Nat.mul_le_mul_left p H]
  have hG2:(q^2+q+1) ≤ 2*q^2 := by have H:=hq.two_le; nlinarith only[H, Nat.mul_le_mul_left q H]
  have hG4:G≤4*(p*q)^2:=by
    have H:=Nat.mul_le_mul hG1 hG2
    dsimp[G];nlinarith only[H]
  have hScale:4*(p*q)^2 ≤ 2*(p*q)^2*r^2:=by
    have H:=Nat.mul_le_mul_right (2*(p*q)^2) (show 2≤r^2 by have H:(2:ℕ)^2≤r^2:=Nat.pow_le_pow_left (by omega) _; norm_num at H; omega)
    nlinarith only[H]
  have hGL:G<s:=lt_of_le_of_lt (hG4.trans hScale) hS
  have hAL:A<s:=by
    have H:p*q≤G:=by
      have J:=Nat.mul_le_mul (show p≤p^2+p+1 by omega) (show q≤q^2+q+1 by omega)
      exact J
    exact lt_of_le_of_lt (hAl.trans H) hGL
  have hA0:0<A:=Nat.mul_pos (by have:=hp.two_le;omega) (by have:=hq.two_le;omega)
  have hG0:0<G:=by dsimp[G];positivity
  have hCA:=prime_coprime_small172 hs hA0 hAL
  have hCG:=prime_coprime_small172 hs hG0 hGL
  have ⟨hF1,hF2⟩:=gcd_shift172 hs.one_le hP hCA
  have ⟨hD1,hD2⟩:=gcd_sigma_shift172 (by dsimp[D];omega) hSigma hCG
  have hF12:F%12=2:=by
    have H:(r-1)%12=10:=by omega
    dsimp[F];rw[Nat.mul_mod r (r-1) 12,hr12,H]
  have hF12':(F+12)%12=2:=by omega
  have hA2:2∣A:=by
    have H:2∣p-1:=by have J:=Nat.odd_iff.mp hOddP;omega
    exact dvd_mul_of_dvd_left H _
  have hGO:Odd G:= (odd_quad162 hOddP).mul (odd_quad162 hOddQ)
  have hCD:G.Coprime D:=odd_gcd_one172 hGO hD1
  have hCD':G.Coprime (D-4):=odd_gcd_one172 hGO hD2
  let W:ℕ := p*q
  let C1:ℕ := r^2*(r-1)+6*r+6
  let C2:ℕ := r^4+r^3+3*r^2+6*r+6
  let C3:ℕ := r^4+4*r^2+7*r+6
  have hAB':W^2*m+6=r^2*s:=by dsimp[W]; nlinarith only[hU,hAB]
  have hMixId : F*G*σ 1 m=D*A*(W*m.totient)+2*C3:=by
    have I:=congrArg (fun z : ℕ => D*z) hP
    have J:=congrArg (fun z : ℕ => F*z) hSigma
    dsimp[F,D,W,C3] at I J ⊢
    zify[hr.one_le,hs.one_le] at I J ⊢
    nlinarith only[I,J]
  have hMix:A.gcd G ∣ C3:=by
    let g:=A.gcd G
    have h1:g∣F*G*σ 1 m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) _
    have h2:g∣D*A*(W*m.totient):=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) _
    rw[hMixId] at h1
    have H:g∣2*C3:=by simpa using Nat.dvd_sub h1 h2
    have hOdd:Odd g:=hGO.of_dvd_nat (Nat.gcd_dvd_right _ _)
    exact hOdd.coprime_two_left.symm.dvd_of_dvd_mul_left H
  have hCarrierP:(r-1)*(W^2*m)=r*W*A*m.totient+C1:=by
    have I:=congrArg (fun z : ℕ => r*z) hP
    have J:=congrArg (fun z : ℕ => (r-1)*z) hAB'
    dsimp[F,W,C1] at I J ⊢
    zify[hr.one_le,hs.one_le] at I J ⊢
    nlinarith only[I,J]
  have hCarrierS:r^2*G*σ 1 m=D*(W^2*m)+C2:=by
    have I:=congrArg (fun z : ℕ => r^2*z) hSigma
    have J:=congrArg (fun z : ℕ => D*z) hAB'
    dsimp[D,C2] at I J ⊢
    nlinarith only[I,J]
  have hC1:A.gcd C1=2:=by
    let g:=A.gcd C1
    have hGA:g∣A:=Nat.gcd_dvd_left _ _
    have hGC:g∣C1:=Nat.gcd_dvd_right _ _
    have h1:g∣(r-1)*(W^2*m):=by
      rw[hCarrierP]
      exact Nat.dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hGA _) _) hGC
    have hAProd:A.Coprime (W^2*m):=(hAW.pow_right 2).mul_right hAM
    have hCProd:g.Coprime (W^2*m):=Nat.Coprime.coprime_dvd_left hGA hAProd
    have h2:g∣r-1:=hCProd.dvd_of_dvd_mul_right h1
    have hE:C1=(r-1)*(r^2+6)+12:=by
      dsimp[C1];zify[hr.one_le];ring
    have h12:g∣12:=by
      rw[hE] at hGC
      have J:g∣(r-1)*(r^2+6)+12-(r-1)*(r^2+6):=
        Nat.dvd_sub hGC (dvd_mul_of_dvd_left h2 (r^2+6))
      have K:(r-1)*(r^2+6)+12-(r-1)*(r^2+6)=12:=by omega
      exact K ▸ J
    have R:(r-1)%12=10:=by omega
    have h10:g∣10:=by
      have H: g ∣ (r-1)%12 := (Nat.dvd_mod_iff h12).2 h2
      simpa only[R] using H
    have hTwo:g∣2:=by
      have H:=Nat.dvd_sub h12 h10
      norm_num at H ⊢
      exact H
    have hC12:2∣C1:=by
      rw[hE]
      exact Nat.dvd_add (dvd_mul_of_dvd_left (by omega:2∣r-1) _) (by decide)
    exact Nat.dvd_antisymm hTwo (Nat.dvd_gcd hA2 hC12)
  have hC2:G.gcd C2=G.gcd m:=by
    have hCop:G.Coprime (D*W^2):=hCD.mul_right (hGW.pow_right 2)
    apply Nat.dvd_antisymm
    · let g:=G.gcd C2
      have hG:g∣G:=Nat.gcd_dvd_left _ _
      have hC:g∣C2:=Nat.gcd_dvd_right _ _
      have hL:g∣r^2*G*σ 1 m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hG _) _
      rw[hCarrierS] at hL
      have hR:g∣D*(W^2*m):=by simpa using Nat.dvd_sub hL hC
      rw[←mul_assoc] at hR
      have hCop':g.Coprime (D*W^2):=Nat.Coprime.coprime_dvd_left hG hCop
      exact Nat.dvd_gcd hG (hCop'.dvd_of_dvd_mul_left hR)
    · let g:=G.gcd m
      have hG:g∣G:=Nat.gcd_dvd_left _ _
      have hM:g∣m:=Nat.gcd_dvd_right _ _
      have hL:g∣r^2*G*σ 1 m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hG _) _
      rw[hCarrierS] at hL
      have hR:g∣D*(W^2*m):=dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hM _) _
      exact Nat.dvd_gcd hG (by simpa using Nat.dvd_sub hL hR)
  change A.gcd F=2 ∧ A.gcd (F+12)=2 ∧ G.Coprime D ∧ G.Coprime (D-4) ∧
    A.gcd G ∣ C3 ∧ A.gcd C1=2 ∧ G.gcd C2=G.gcd m
  exact ⟨gcd_two172 hA2 hF12 hF1,gcd_two172 hA2 hF12' hF2,
    hCD,hCD',hMix,hC1,hC2⟩

end Pair78
namespace Pair78

/-- Only the already-established large ordered two-square shape and
coprimality hypotheses are used; no result from another open PR is imported. -/
private def CrossSector172 (u r s j d : ℕ) : Prop :=
  j=1 ∧ d=1 ∧ 4096≤r ∧ r%12=11 ∧ ∃ p q m : ℕ,
    p.Prime ∧ q.Prime ∧ r<p ∧ p<q ∧ p.Coprime m ∧ q.Coprime m ∧
    u=p^2*q^2*m ∧ ((p-1)*(q-1)).Coprime (p*q) ∧
    ((p-1)*(q-1)).Coprime m ∧
    ((p^2+p+1)*(q^2+q+1)).Coprime (p*q) ∧
    2*(p*q)^2*r^2<s

private def CrossGcd172 (r p q m : ℕ) : Prop :=
  let A := (p-1)*(q-1)
  let F := r*(r-1)
  let G := (p^2+p+1)*(q^2+q+1)
  let D := r^2+r+1
  A.gcd F=2 ∧ A.gcd (F+12)=2 ∧
  G.Coprime D ∧ G.Coprime (D-4) ∧
  A.gcd G ∣ r^4+4*r^2+7*r+6 ∧
  A.gcd (r^2*(r-1)+6*r+6)=2 ∧
  G.gcd (r^4+r^3+3*r^2+6*r+6)=G.gcd m

end Pair78

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R97
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

/-- Configurations outside the large, coprime, ordered two-square sector. -/
def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    ¬Pair78.CrossSector172 u r s j d → False

/-- Inside this sector all seven exact gcd restrictions hold. -/
def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    Pair78.CrossSector172 u r s j d →
    (∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ r<p ∧ p<q ∧
      p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
      2*(p*q)^2*r^2<s ∧ Pair78.CrossGcd172 r p q m) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro general cross u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:Pair78.CrossSector172 u r s j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,hr12,p,q,m,hp,hq,hrp,hpq,hcp,hcq,hU,hAW,hAM,hGW,hS⟩:=H
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    have hOddP:Odd p:=hp.odd_of_ne_two (by omega)
    have hOddQ:Odd q:=hq.odd_of_ne_two (by omega)
    have hGcd:=Pair78.moment_cross_gcd172 hr hs hrs hp hq hpq.ne hR hr12 hrp hpq hOddP hOddQ hcp hcq
      hU hab' hAW hAM hGW hphi hsig hS
    exact cross u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h
      ⟨p,q,m,hp,hq,hrp,hpq,hcp,hcq,hU,hS,hGcd⟩
  · exact general u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R97
