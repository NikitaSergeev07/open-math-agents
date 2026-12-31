import OMAStatements.S_oeis_a301776

-- Credit: @wesleyfei1 for the modulo-210 precursor (R1). Finite extension by @NikitaSergeev07.

/-!
Exact finite obstruction sieve for Goldbach endpoints.

The modulo-210 precursor R1 is rederived only as a prerequisite. Lift its
three classes successively modulo 11, 13 and 17. Each discarded class
has a verified missing deficit t <= 100; the kernel checks every split
a+(t-a), not a probabilistic primality test. For p > 219 outside the
retained list, at least one of the first 101 upper-half sums has no
representation by primes <= p. The retained lists have 12, 71 and 601 entries at moduli 2310, 30030 and 510510. This
strengthens the finite modular screen, not the conjecture to finiteness. R218 extends the exact checked obstruction certificates to the primorial through 19. The 601 prior classes have 11419 lifts, of which 5578 are rejected by explicit deficits at most 83; 5841 remain. The count bound is 220 + 5841*(N/9699690+1), roughly a 49 percent reduction in the prior asymptotic coefficient. No finiteness conclusion is made.
R224 generalizes the forced pattern: every unique admissible unordered split forces both prime offsets. For every finite set of additional primes above 200, the Chinese remainder theorem bounds each surviving residue cylinder by the product of those primes minus the number of its forced offsets. The resulting endpoint-count bound is uniform in N and the chosen extra primes, rather than a fixed additional list of moduli. The three remaining hypotheses now retain the entire adaptive forced pattern. No claim of finiteness is made.
Compare Dev Singh et al., Is it solved? 2612.00956, for related analytic
rarity and the square-root predecessor-count bound; no priority claim for
that bound or the modulo-210 argument.
-/
namespace OMA.R_oeis_a301776_R2

open OMA.S_oeis_a301776

private theorem large_prime_mod_ne_zero {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) (hgt : m < q) : q % m ≠ 0 := by
  intro hz
  exact (Nat.ne_of_lt hgt) ((Nat.dvd_prime_two_le hq hm).mp (Nat.dvd_of_mod_eq_zero hz))

private theorem deficit_representation {p t : ℕ} (hp : p.Prime)
    (ht : 2 * t + 2 < p) (hg : goldbachUpTo p) :
    ∃ a ≤ t, (p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime := by
  have he : Even (2 * p - 2 * t) := ⟨p - t, by omega⟩
  obtain ⟨q, r, hq, hr, hqp, hrp, hs⟩ := hg (2 * p - 2 * t) (by omega) (by omega) he
  have hpo := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo := hq.eq_two_or_odd.resolve_left (by omega)
  have hro := hr.eq_two_or_odd.resolve_left (by omega)
  let a := (p - q) / 2
  have ha : 2 * a = p - q := by dsimp [a]; omega
  have hq' : p - 2 * a = q := by omega
  have hr' : p - 2 * (t - a) = r := by omega
  exact ⟨a, by omega, by simpa only [hq'] using hq, by simpa only [hr'] using hr⟩

private theorem quartet {p : ℕ} (hp : p.Prime) (hb : 17 < p) (hg : goldbachUpTo p) :
    (p - 2).Prime ∧ (p - 6).Prime ∧ (p - 8).Prime := by
  obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 1) (by omega) hg
  have hTwo : (p - 2).Prime := by
    interval_cases a
    · simpa using hpb
    · simpa using hpa
  have hmod : p % 3 = 1 := by
    have h1 := large_prime_mod_ne_zero hp (by decide : 2 ≤ 3) (by omega)
    have h2 := large_prime_mod_ne_zero hTwo (by decide : 2 ≤ 3) (by omega)
    omega
  have hbad (d : ℕ) (hd : d % 3 = 2) (hsmall : d ≤ 5) : ¬ (p - 2 * d).Prime := by
    intro h
    exact large_prime_mod_ne_zero h (by decide : 2 ≤ 3) (by omega) (by omega)
  have hSix : (p - 6).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 3) (by omega) hg
    interval_cases a
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · simpa using hpa
  have hEight : (p - 8).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 5) (by omega) hg
    interval_cases a
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpa
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpa)).elim
  exact ⟨hTwo, hSix, hEight⟩

private theorem quartet_residue {p : ℕ} (hp : p.Prime) (hb : 17 < p)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    p % 210 = 199 ∨ p % 210 = 109 ∨ p % 210 = 19 := by
  have hp2 := hp.eq_two_or_odd.resolve_left (by omega)
  have h03 := large_prime_mod_ne_zero hp (by decide : 2 ≤ 3) (by omega)
  have h23 := large_prime_mod_ne_zero hTwo (by decide : 2 ≤ 3) (by omega)
  have hp3 : p % 3 = 1 := by omega
  have avoid (c m : ℕ) (hc : c ≤ 8) (hm : 2 ≤ m) (hm' : m ≤ 7)
      (hq : (p - c).Prime) : p % m ≠ c % m := by
    intro h
    exact large_prime_mod_ne_zero hq hm (by omega) (Nat.sub_mod_eq_zero_of_mod_eq h)
  have h05 : p % 5 ≠ 0 := large_prime_mod_ne_zero hp (by decide) (by omega)
  have h25 : p % 5 ≠ 2 := by simpa using avoid 2 5 (by decide) (by decide) (by decide) hTwo
  have h65 : p % 5 ≠ 1 := by simpa using avoid 6 5 (by decide) (by decide) (by decide) hSix
  have h85 : p % 5 ≠ 3 := by simpa using avoid 8 5 (by decide) (by decide) (by decide) hEight
  have hp5 : p % 5 = 4 := by omega
  have h07 : p % 7 ≠ 0 := large_prime_mod_ne_zero hp (by decide) (by omega)
  have h27 : p % 7 ≠ 2 := by simpa using avoid 2 7 (by decide) (by decide) (by decide) hTwo
  have h67 : p % 7 ≠ 6 := by simpa using avoid 6 7 (by decide) (by decide) (by decide) hSix
  have h87 : p % 7 ≠ 1 := by simpa using avoid 8 7 (by decide) (by decide) (by decide) hEight
  have hp7 : p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 := by omega
  clear hp hb hTwo hSix hEight h03 h23 avoid h05 h25 h65 h85 h07 h27 h67 h87
  omega

private theorem prime_coprime_210 {q : ℕ} (hq : q.Prime) (h : 7 < q) : q.Coprime 210 := by
  have notDvd (d : ℕ) (hd : 0 < d) (hle : d ≤ 7) : ¬ q ∣ d :=
    fun he => (not_le_of_gt (lt_of_le_of_lt hle h)) (Nat.le_of_dvd hd he)
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 210 = 2 * 3 * 5 * 7 by decide]
  simp only [hq.dvd_mul, notDvd 2 (by decide) (by decide), notDvd 3 (by decide) (by decide),
    notDvd 5 (by decide) (by decide), notDvd 7 (by decide) (by decide), or_self, not_false_eq_true]

private theorem force_deficit {p r t d : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 2 * t + 7 < p) (htr : 2 * t ≤ 210) (hr : p % 210 = r)
    (certificate : ∀ a : Fin (t + 1),
      ((r + 210 - 2 * a.val) % 210).Coprime 210 →
      ((r + 210 - 2 * (t - a.val)) % 210).Coprime 210 →
      a.val = d ∨ t - a.val = d) : (p - 2 * d).Prime := by
  have applySieve (a : ℕ) (ha : a ≤ t) (haPrime : (p - 2 * a).Prime) :
      ((r + 210 - 2 * a) % 210).Coprime 210 := by
    have he : (r + 210 - 2 * a) % 210 = (p - 2 * a) % 210 := by omega
    rw [he, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact prime_coprime_210 haPrime (by omega)
  obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := t) (by omega) hg
  rcases certificate ⟨a, by omega⟩ (applySieve a ha hpa)
      (applySieve (t - a) (by omega) hpb) with hd | hd
  · simpa only [← hd] using hpa
  · simpa only [← hd] using hpb

private theorem pattern199 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 199)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 10, 13} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 23) (by omega) (by decide) hr (by decide)

private theorem pattern109 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 109)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 6, 10, 13, 15} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 9) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 17) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 15) (by omega) (by decide) hr (by decide)

private theorem pattern19 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 19)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 9, 10, 15, 16, 19} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 9) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 15) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 17) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 23) (by omega) (by decide) hr (by decide)

/-- The first 101 upper-half deficits suffice for the finite sieve. -/
private def SmallCover188 (p:ℕ):Prop :=
  ∀ t ≤ 100, ∃ a ≤ t,(p-2*a).Prime∧(p-2*(t-a)).Prime

private theorem cover_from_goldbach188 {p:ℕ}(hp:p.Prime)(hb:219 < p)(hg:goldbachUpTo p):
    SmallCover188 p:=by
  intro t ht
  exact deficit_representation hp (by omega) hg

/-- Lift the current residue classes to the next modulus. -/
private def lift188 (M l : ℕ) (R : List ℕ) : List ℕ :=
  R.flatMap (fun r => (List.range l).map (fun j => r+M*j))

/-- The arithmetic condition for both candidates in the upper-half sum. -/
private def pair188 (M r t a : ℕ) : Bool :=
  (Nat.gcd ((r+M-2*a)%M) M == 1) &&
  (Nat.gcd ((r+M-2*(t-a))%M) M == 1)

private def gap188 (M r t : ℕ) : Bool :=
  (List.range (t+1)).all (fun a=> !(pair188 M r t a))

/-- A row has a residue and its exact obstruction index.
The sentinel 101 retains the residue for the next stage. -/
private def row188 (M : ℕ) (e : ℕ×ℕ) : Bool :=
  if e.2=101 then true else decide (e.2 ≤ 100) && gap188 M e.1 e.2

private def keep188 (rows : List (ℕ×ℕ)) : List ℕ :=
  (rows.filter (fun e=>e.2==101)).map Prod.fst

private theorem large_prime_coprime188 {q M:ℕ}(hq:q.Prime)(h:19 < q)
    (hM:M∣9699690):q.Coprime M:=by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have H:=dvd_trans hd hM
  have no (d:ℕ)(hpos:0 < d)(hd:d ≤ 19):¬q∣d:=fun E=>by
    have J:=Nat.le_of_dvd hpos E
    omega
  rw[show 9699690=2*3*5*7*11*13*17*19 by decide] at H
  simp only [hq.dvd_mul,no 2 (by decide) (by decide),no 3 (by decide) (by decide),
    no 5 (by decide) (by decide),no 7 (by decide) (by decide),
    no 11 (by decide) (by decide),no 13 (by decide) (by decide),
    no 17 (by decide) (by decide),no 19 (by decide) (by decide),or_self] at H

private theorem offset_coprime188 {p M a:ℕ}(hM:200 ≤ M)(hD:M∣9699690)
    (hP:19+2*a < p)(ha:a ≤ 100)(hp:(p-2*a).Prime):
    ((p%M+M-2*a)%M).Coprime M:=by
  have h1:p%M+M≡p [MOD M]:=by
    change (p%M+M)%M=p%M
    rw[Nat.add_mod_right,Nat.mod_mod]
  have h2:(p%M+M-2*a)≡(p-2*a) [MOD M]:=
    h1.sub (by omega) (by omega) (Nat.ModEq.refl _)
  have he:(p%M+M-2*a)%M=(p-2*a)%M:=h2
  rw[he,Nat.Coprime,←Nat.gcd_rec,Nat.gcd_comm]
  exact large_prime_coprime188 hp (by omega) hD

/-- No certified rejected class can contain a sufficiently large
prime with the Goldbach endpoint property. -/
theorem reject_sound188 {p M r t:ℕ}(hp:p.Prime)(hs:SmallCover188 p)
    (hb:219 < p)(hM:200 ≤ M)(hD:M∣9699690)(hr:p%M=r)
    (ht:t ≤ 100)(hGap:gap188 M r t=true):False:=by
  obtain ⟨a,ha,hA,hB⟩:=hs t ht
  have C:=offset_coprime188 hM hD (by omega:19+2*a < p) (by omega) hA
  have D:=offset_coprime188 hM hD (by omega:19+2*(t-a)<p) (by omega) hB
  rw[hr] at C D
  have E:Nat.gcd ((r+M-2*a)%M) M=1:=C
  have F:Nat.gcd ((r+M-2*(t-a))%M) M=1:=D
  have G:=List.all_eq_true.mp hGap a (List.mem_range.mpr (by omega:a < t+1))
  simp[pair188,E,F] at G

private theorem lift_mem188 {p M l:ℕ}{R:List ℕ}(hM:0 < M)(hl:0 < l)
    (h:p%M∈R):p%(M*l)∈lift188 M l R:=by
  let r:=p%(M*l)
  let j:=r/M
  have hr:r < M*l:=Nat.mod_lt _ (Nat.mul_pos hM hl)
  have hrem:r%M=p%M:=Nat.mod_mod_of_dvd _ (dvd_mul_right M l)
  have hj:j < l:=(Nat.div_lt_iff_lt_mul hM).mpr (by simpa only[mul_comm] using hr)
  have he:r=p%M+M*j:=by
    have E:=Nat.mod_add_div r M
    rw[hrem] at E
    exact E.symm
  apply List.mem_flatMap.mpr
  exact ⟨p%M,h,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,he.symm⟩⟩

/-- The reusable sieve step does not depend on the concrete table,
only the independently checked gap certificates and exact coverage. -/
theorem sieve_step188 {p M l:ℕ}{prev:List ℕ}{rows:List (ℕ×ℕ)}
    (hp:p.Prime)(hs:SmallCover188 p)(hb:219 < p)
    (hM:0 < M)(hl:0 < l)(hBig:200 ≤ M*l)(hD:M*l∣9699690)
    (hPrev:p%M∈prev)
    (cover:rows.map Prod.fst=lift188 M l prev)
    (check:rows.all (row188 (M*l))=true):
    p%(M*l)∈keep188 rows:=by
  have H:=lift_mem188 hM hl hPrev
  rw[←cover] at H
  obtain ⟨e,he,hre⟩:=List.mem_map.mp H
  by_cases hKeep:e.2=101
  · exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp[hKeep]⟩,hre⟩
  · have V:=List.all_eq_true.mp check e he
    have E : (decide (e.2 ≤ 100) && gap188 (M*l) e.1 e.2) = true := by
      simpa only[row188,if_neg hKeep] using V
    have ht:e.2 ≤ 100:=of_decide_eq_true (Bool.and_eq_true_iff.mp E).1
    have hGap:gap188 (M*l) e.1 e.2=true:=(Bool.and_eq_true_iff.mp E).2
    exact False.elim (reject_sound188 hp hs hb hBig hD hre.symm ht hGap)

private theorem quartet_small188 {p : ℕ} (hp : p.Prime) (hb : 17 < p) (hs : SmallCover188 p) :
    (p - 2).Prime ∧ (p - 6).Prime ∧ (p - 8).Prime := by
  obtain ⟨a, ha, hpa, hpb⟩ := hs 1 (by decide)
  have hTwo : (p - 2).Prime := by
    interval_cases a
    · simpa using hpb
    · simpa using hpa
  have hmod : p % 3 = 1 := by
    have h1 := large_prime_mod_ne_zero hp (by decide : 2 ≤ 3) (by omega)
    have h2 := large_prime_mod_ne_zero hTwo (by decide : 2 ≤ 3) (by omega)
    omega
  have hbad (d : ℕ) (hd : d % 3 = 2) (hsmall : d ≤ 5) : ¬ (p - 2 * d).Prime := by
    intro h
    exact large_prime_mod_ne_zero h (by decide : 2 ≤ 3) (by omega) (by omega)
  have hSix : (p - 6).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := hs 3 (by decide)
    interval_cases a
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · simpa using hpa
  have hEight : (p - 8).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := hs 5 (by decide)
    interval_cases a
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpa
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpa)).elim
  exact ⟨hTwo, hSix, hEight⟩


private def base188 : List ℕ := [19,109,199]
private def table11_0188 : List (ℕ×ℕ) := [
  (19,5), (229,11), (439,17), (649,0), (859,101), (1069,1), (1279,101), (1489,101),
  (1699,23), (1909,3), (2119,9), (109,101), (319,0), (529,9), (739,1), (949,101),
  (1159,17), (1369,101), (1579,3), (1789,101), (1999,5), (2209,11), (199,101), (409,1),
  (619,101), (829,23), (1039,101), (1249,3), (1459,101), (1669,5), (1879,11), (2089,101),
  (2299,0)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check11_0188 : table11_0188.all (row188 2310)=true := by decide
private def table11188 : List (ℕ×ℕ) := table11_0188
private theorem check11188 : table11188.all (row188 2310)=true := by
  simp only [table11188,List.all_append,check11_0188,Bool.and_self]
private def allow11188 : List ℕ := keep188 table11188
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover11188 : table11188.map Prod.fst=lift188 210 11 base188 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem count11188 : allow11188.length=12 := by decide
private def table13_0188 : List (ℕ×ℕ) := [
  (859,101), (3169,101), (5479,3), (7789,1), (10099,101), (12409,11), (14719,101), (17029,23),
  (19339,5), (21649,15), (23959,0), (26269,101), (28579,9), (1279,9), (3589,101), (5899,101),
  (8209,3), (10519,1), (12829,101), (15139,11), (17449,21), (19759,23), (22069,5), (24379,15),
  (26689,0), (28999,27), (1489,11), (3799,101), (6109,23), (8419,5), (10729,15), (13039,0),
  (15349,101), (17659,9), (19969,101), (22279,27), (24589,3), (26899,1), (29209,101), (109,101),
  (2419,101), (4729,101), (7039,3), (9349,1), (11659,101), (13969,11), (16279,101), (18589,9),
  (20899,5), (23209,15), (25519,0), (27829,101), (949,0), (3259,101), (5569,101), (7879,33),
  (10189,101), (12499,3), (14809,1), (17119,101), (19429,11), (21739,101), (24049,9), (26359,5),
  (28669,15), (1369,15), (3679,0), (5989,101), (8299,101), (10609,101), (12919,101), (15229,3),
  (17539,1), (19849,101), (22159,11), (24469,101), (26779,9), (29089,5), (1789,5), (4099,15),
  (6409,0), (8719,101), (11029,101), (13339,101), (15649,101), (17959,3), (20269,1), (22579,101),
  (24889,11), (27199,101), (29509,9), (199,15), (2509,0), (4819,101), (7129,9), (9439,101),
  (11749,101), (14059,3), (16369,1), (18679,101), (20989,11), (23299,101), (25609,101), (27919,5),
  (619,5), (2929,101), (5239,0), (7549,101), (9859,101), (12169,101), (14479,101), (16789,3),
  (19099,1), (21409,101), (23719,11), (26029,101), (28339,101), (1039,101), (3349,5), (5659,101),
  (7969,0), (10279,101), (12589,101), (14899,101), (17209,101), (19519,3), (21829,1), (24139,101),
  (26449,11), (28759,101), (1459,101), (3769,9), (6079,5), (8389,15), (10699,0), (13009,101),
  (15319,101), (17629,101), (19939,101), (22249,3), (24559,1), (26869,101), (29179,11), (2089,101),
  (4399,101), (6709,101), (9019,101), (11329,3), (13639,1), (15949,101), (18259,11), (20569,101),
  (22879,101), (25189,5), (27499,101), (29809,0)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check13_0188 : table13_0188.all (row188 30030)=true := by decide
private def table13188 : List (ℕ×ℕ) := table13_0188
private theorem check13188 : table13188.all (row188 30030)=true := by
  simp only [table13188,List.all_append,check13_0188,Bool.and_self]
private def allow13188 : List ℕ := keep188 table13188
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover13188 : table13188.map Prod.fst=lift188 2310 13 allow11188 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem count13188 : allow13188.length=71 := by decide
private def table17_0188 : List (ℕ×ℕ) := [
  (859,101), (30889,0), (60919,5), (90949,101), (120979,101), (151009,17), (181039,3), (211069,101),
  (241099,101), (271129,15), (301159,23), (331189,101), (361219,11), (391249,101), (421279,1), (451309,101),
  (481339,9), (3169,71), (33199,17), (63229,3), (93259,27), (123289,101), (153319,15), (183349,23),
  (213379,101), (243409,11), (273439,101), (303469,1), (333499,101), (363529,9), (393559,101), (423589,0),
  (453619,5), (483649,71), (10099,9), (40129,101), (70159,0), (100189,5), (130219,101), (160249,101),
  (190279,17), (220309,3), (250339,101), (280369,101), (310399,15), (340429,23), (370459,101), (400489,11),
  (430519,101), (460549,1), (490579,101), (14719,101), (44749,101), (74779,15), (104809,23), (134839,101),
  (164869,11), (194899,101), (224929,1), (254959,101), (284989,9), (315019,101), (345049,0), (375079,5),
  (405109,101), (435139,101), (465169,17), (495199,3), (26269,23), (56299,101), (86329,11), (116359,101),
  (146389,1), (176419,101), (206449,9), (236479,101), (266509,0), (296539,5), (326569,101), (356599,101),
  (386629,17), (416659,3), (446689,101), (476719,101), (506749,15), (3589,1), (33619,101), (63649,9),
  (93679,101), (123709,0), (153739,5), (183769,101), (213799,101), (243829,17), (273859,3), (303889,27),
  (333919,101), (363949,15), (393979,23), (424009,101), (454039,11), (484069,101), (5899,0), (35929,5),
  (65959,41), (95989,101), (126019,17), (156049,3), (186079,27), (216109,101), (246139,15), (276169,23),
  (306199,101), (336229,11), (366259,101), (396289,1), (426319,101), (456349,9), (486379,101), (12829,41),
  (42859,1), (72889,101), (102919,9), (132949,101), (162979,0), (193009,5), (223039,101), (253069,101),
  (283099,17), (313129,3), (343159,27), (373189,83), (403219,15), (433249,23), (463279,101), (493309,11),
  (3799,5), (33829,101), (63859,101), (93889,17), (123919,3), (153949,101), (183979,101), (214009,15),
  (244039,23), (274069,101), (304099,11), (334129,101), (364159,1), (394189,101), (424219,9), (454249,101),
  (484279,0), (15349,17), (45379,3), (75409,101), (105439,101), (135469,15), (165499,23), (195529,101),
  (225559,11), (255589,101), (285619,1), (315649,101), (345679,9), (375709,101), (405739,0), (435769,5),
  (465799,101), (495829,101), (19969,101), (49999,1), (80029,101), (110059,9), (140089,101), (170119,0),
  (200149,5), (230179,101), (260209,101), (290239,17), (320269,3), (350299,101), (380329,101), (410359,15),
  (440389,23), (470419,101), (500449,11), (29209,11), (59239,101), (89269,1), (119299,101), (149329,9),
  (179359,101), (209389,0), (239419,5), (269449,101), (299479,101), (329509,17), (359539,3), (389569,101)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_0188 : table17_0188.all (row188 510510)=true := by decide
private def table17_1188 : List (ℕ×ℕ) := [
  (419599,101), (449629,15), (479659,23), (509689,101), (109,101), (30139,101), (60169,3), (90199,101),
  (120229,101), (150259,15), (180289,101), (210319,9), (240349,11), (270379,101), (300409,1), (330439,101),
  (360469,101), (390499,17), (420529,0), (450559,5), (480589,101), (2419,101), (32449,15), (62479,101),
  (92509,9), (122539,11), (152569,101), (182599,1), (212629,101), (242659,101), (272689,17), (302719,0),
  (332749,5), (362779,101), (392809,101), (422839,101), (452869,3), (482899,101), (4729,11), (34759,101),
  (64789,1), (94819,101), (124849,101), (154879,17), (184909,0), (214939,5), (244969,101), (274999,101),
  (305029,33), (335059,3), (365089,101), (395119,101), (425149,15), (455179,101), (485209,9), (11659,101),
  (41689,101), (71719,15), (101749,101), (131779,9), (161809,11), (191839,101), (221869,1), (251899,101),
  (281929,101), (311959,17), (341989,0), (372019,5), (402049,101), (432079,101), (462109,101), (492139,3),
  (16279,101), (46309,101), (76339,17), (106369,0), (136399,5), (166429,101), (196459,101), (226489,101),
  (256519,3), (286549,27), (316579,101), (346609,15), (376639,101), (406669,9), (436699,11), (466729,101),
  (496759,1), (27829,0), (57859,5), (87889,101), (117919,101), (147949,101), (177979,3), (208009,101),
  (238039,101), (268069,15), (298099,101), (328129,9), (358159,11), (388189,101), (418219,1), (448249,101),
  (478279,101), (508309,17), (3259,9), (33289,11), (63319,101), (93349,1), (123379,101), (153409,101),
  (183439,17), (213469,0), (243499,5), (273529,101), (303559,101), (333589,33), (363619,3), (393649,101),
  (423679,101), (453709,15), (483739,101), (5569,101), (35599,101), (65629,17), (95659,0), (125689,5),
  (155719,101), (185749,101), (215779,33), (245809,3), (275839,101), (305869,101), (335899,15), (365929,101),
  (395959,9), (425989,11), (456019,101), (486049,1), (10189,3), (40219,101), (70249,41), (100279,15),
  (130309,101), (160339,9), (190369,11), (220399,101), (250429,1), (280459,101), (310489,101), (340519,17),
  (370549,0), (400579,5), (430609,101), (460639,101), (490669,33), (17119,0), (47149,5), (77179,101),
  (107209,101), (137239,33), (167269,3), (197299,101), (227329,101), (257359,15), (287389,101), (317419,9),
  (347449,11), (377479,101), (407509,1), (437539,101), (467569,101), (497599,17), (21739,15), (51769,22),
  (81799,9), (111829,11), (141859,101), (171889,1), (201919,101), (231949,101), (261979,17), (292009,0),
  (322039,5), (352069,101), (382099,101), (412129,33), (442159,3), (472189,24), (502219,101), (5989,101),
  (36019,15), (66049,101), (96079,9), (126109,11), (156139,101), (186169,1), (216199,101), (246229,101)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_1188 : table17_1188.all (row188 510510)=true := by decide
private def table17_2188 : List (ℕ×ℕ) := [
  (276259,17), (306289,0), (336319,5), (366349,101), (396379,101), (426409,101), (456439,3), (486469,101),
  (8299,11), (38329,101), (68359,1), (98389,101), (128419,101), (158449,17), (188479,0), (218509,5),
  (248539,101), (278569,101), (308599,101), (338629,3), (368659,101), (398689,101), (428719,15), (458749,101),
  (488779,9), (10609,101), (40639,17), (70669,0), (100699,5), (130729,101), (160759,101), (190789,101),
  (220819,3), (250849,101), (280879,101), (310909,15), (340939,101), (370969,9), (400999,11), (431029,101),
  (461059,1), (491089,101), (12919,101), (42949,101), (72979,33), (103009,3), (133039,101), (163069,32),
  (193099,15), (223129,101), (253159,9), (283189,11), (313219,101), (343249,1), (373279,101), (403309,101),
  (433339,17), (463369,0), (493399,5), (19849,101), (49879,101), (79909,17), (109939,0), (139969,5),
  (169999,101), (200029,101), (230059,101), (260089,3), (290119,101), (320149,29), (350179,15), (380209,101),
  (410239,9), (440269,11), (470299,101), (500329,1), (24469,3), (54499,27), (84529,101), (114559,15),
  (144589,101), (174619,9), (204649,11), (234679,101), (264709,1), (294739,101), (324769,101), (354799,17),
  (384829,0), (414859,5), (444889,101), (474919,101), (504949,101), (8719,101), (38749,3), (68779,101),
  (98809,101), (128839,15), (158869,101), (188899,9), (218929,11), (248959,101), (278989,1), (309019,101),
  (339049,101), (369079,17), (399109,0), (429139,5), (459169,101), (489199,101), (11029,15), (41059,101),
  (71089,9), (101119,11), (131149,101), (161179,1), (191209,101), (221239,101), (251269,17), (281299,0),
  (311329,5), (341359,101), (371389,101), (401419,101), (431449,3), (461479,101), (491509,101), (13339,101),
  (43369,1), (73399,101), (103429,101), (133459,17), (163489,0), (193519,5), (223549,101), (253579,101),
  (283609,101), (313639,3), (343669,101), (373699,101), (403729,15), (433759,101), (463789,9), (493819,11),
  (15649,17), (45679,0), (75709,5), (105739,101), (135769,101), (165799,33), (195829,3), (225859,101),
  (255889,101), (285919,15), (315949,101), (345979,9), (376009,11), (406039,101), (436069,1), (466099,101),
  (496129,101), (22579,11), (52609,101), (82639,1), (112669,101), (142699,101), (172729,17), (202759,0),
  (232789,5), (262819,101), (292849,101), (322879,101), (352909,3), (382939,101), (412969,101), (442999,15),
  (473029,101), (503059,9), (27199,35), (57229,101), (87259,101), (117289,3), (147319,27), (177349,101),
  (207379,15), (237409,101), (267439,9), (297469,11), (327499,101), (357529,1), (387559,101), (417589,101),
  (447619,17), (477649,0), (507679,5), (4819,5), (34849,101), (64879,101), (94909,101), (124939,3)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_2188 : table17_2188.all (row188 510510)=true := by decide
private def table17_3188 : List (ℕ×ℕ) := [
  (154969,101), (184999,101), (215029,15), (245059,101), (275089,101), (305119,11), (335149,101), (365179,1),
  (395209,101), (425239,9), (455269,23), (485299,0), (9439,101), (39469,101), (69499,11), (99529,101),
  (129559,1), (159589,101), (189619,9), (219649,23), (249679,0), (279709,5), (309739,101), (339769,101),
  (369799,101), (399829,3), (429859,101), (459889,101), (489919,15), (11749,1), (41779,101), (71809,9),
  (101839,23), (131869,0), (161899,5), (191929,41), (221959,101), (251989,32), (282019,3), (312049,27),
  (342079,101), (372109,15), (402139,101), (432169,101), (462199,11), (492229,101), (18679,15), (48709,101),
  (78739,101), (108769,11), (138799,41), (168829,1), (198859,101), (228889,9), (258919,23), (288949,0),
  (318979,5), (349009,101), (379039,101), (409069,29), (439099,3), (469129,101), (499159,101), (23299,23),
  (53329,0), (83359,5), (113389,38), (143419,101), (173449,101), (203479,3), (233509,42), (263539,101),
  (293569,15), (323599,101), (353629,101), (383659,11), (413689,57), (443719,1), (473749,101), (503779,9),
  (25609,101), (55639,101), (85669,3), (115699,101), (145729,101), (175759,15), (205789,101), (235819,101),
  (265849,11), (295879,101), (325909,1), (355939,101), (385969,9), (415999,23), (446029,0), (476059,5),
  (506089,101), (2929,101), (32959,101), (62989,101), (93019,15), (123049,11), (153079,101), (183109,1),
  (213139,101), (243169,15), (273199,23), (303229,0), (333259,5), (363289,101), (393319,101), (423349,101),
  (453379,3), (483409,101), (7549,101), (37579,23), (67609,0), (97639,5), (127669,101), (157699,101),
  (187729,101), (217759,3), (247789,101), (277819,101), (307849,101), (337879,101), (367909,27), (397939,11),
  (427969,101), (457999,1), (488029,101), (9859,101), (39889,101), (69919,101), (99949,3), (129979,101),
  (160009,101), (190039,15), (220069,57), (250099,9), (280129,11), (310159,101), (340189,1), (370219,101),
  (400249,101), (430279,23), (460309,0), (490339,5), (12169,101), (42199,101), (72229,101), (102259,101),
  (132289,101), (162319,11), (192349,101), (222379,1), (252409,101), (282439,101), (312469,23), (342499,0),
  (372529,5), (402559,101), (432589,101), (462619,101), (492649,3), (14479,101), (44509,11), (74539,101),
  (104569,1), (134599,101), (164629,101), (194659,23), (224689,0), (254719,5), (284749,101), (314779,101),
  (344809,101), (374839,3), (404869,101), (434899,101), (464929,101), (494959,101), (21409,3), (51439,101),
  (81469,101), (111499,101), (141529,101), (171559,101), (201589,11), (231619,101), (261649,1), (291679,101),
  (321709,101), (351739,23), (381769,0), (411799,5), (441829,101), (471859,101), (501889,101), (26029,1)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_3188 : table17_3188.all (row188 510510)=true := by decide
private def table17_4188 : List (ℕ×ℕ) := [
  (56059,101), (86089,57), (116119,23), (146149,0), (176179,5), (206209,101), (236239,101), (266269,101),
  (296299,3), (326329,27), (356359,101), (386389,21), (416419,101), (446449,21), (476479,11), (506509,57),
  (28339,0), (58369,5), (88399,101), (118429,101), (148459,101), (178489,3), (208519,27), (238549,101),
  (268579,15), (298609,101), (328639,101), (358669,11), (388699,101), (418729,1), (448759,101), (478789,9),
  (508819,23), (1039,1), (31069,101), (61099,9), (91129,23), (121159,0), (151189,5), (181219,101),
  (211249,101), (241279,101), (271309,3), (301339,101), (331369,101), (361399,15), (391429,101), (421459,101),
  (451489,11), (481519,101), (5659,101), (35689,3), (65719,33), (95749,101), (125779,101), (155809,101),
  (185839,15), (215869,11), (245899,101), (275929,1), (305959,101), (335989,15), (366019,23), (396049,0),
  (426079,5), (456109,101), (486139,101), (10279,101), (40309,1), (70339,101), (100369,101), (130399,23),
  (160429,0), (190459,5), (220489,101), (250519,101), (280549,101), (310579,3), (340609,101), (370639,101),
  (400669,33), (430699,101), (460729,101), (490759,11), (12589,23), (42619,0), (72649,5), (102679,101),
  (132709,101), (162739,101), (192769,3), (222799,101), (252829,101), (282859,15), (312889,101), (342919,9),
  (372949,11), (402979,101), (433009,1), (463039,101), (493069,101), (14899,101), (44929,101), (74959,3),
  (104989,101), (135019,101), (165049,101), (195079,101), (225109,101), (255139,11), (285169,101), (315199,1),
  (345229,101), (375259,101), (405289,23), (435319,0), (465349,5), (495379,101), (17209,101), (47239,101),
  (77269,101), (107299,101), (137329,11), (167359,101), (197389,1), (227419,101), (257449,33), (287479,23),
  (317509,0), (347539,5), (377569,101), (407599,101), (437629,101), (467659,3), (497689,33), (24139,101),
  (54169,101), (84199,101), (114229,3), (144259,101), (174289,101), (204319,101), (234349,101), (264379,101),
  (294409,11), (324439,101), (354469,1), (384499,101), (414529,101), (444559,23), (474589,0), (504619,5),
  (28759,101), (58789,11), (88819,101), (118849,1), (148879,101), (178909,101), (208939,23), (238969,0),
  (268999,5), (299029,101), (329059,101), (359089,101), (389119,3), (419149,101), (449179,101), (479209,101),
  (509239,101), (1459,27), (31489,101), (61519,15), (91549,101), (121579,9), (151609,11), (181639,101),
  (211669,1), (241699,101), (271729,101), (301759,23), (331789,0), (361819,5), (391849,35), (421879,101),
  (451909,101), (481939,3), (13009,101), (43039,9), (73069,11), (103099,101), (133129,1), (163159,101),
  (193189,101), (223219,23), (253249,0), (283279,5), (313309,101), (343339,101), (373369,101), (403399,3)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_4188 : table17_4188.all (row188 510510)=true := by decide
private def table17_5188 : List (ℕ×ℕ) := [
  (433429,101), (463459,101), (493489,15), (15319,1), (45349,101), (75379,101), (105409,23), (135439,0),
  (165469,5), (195499,101), (225529,101), (255559,101), (285589,3), (315619,101), (345649,101), (375679,15),
  (405709,101), (435739,9), (465769,11), (495799,101), (17629,0), (47659,5), (77689,101), (107719,101),
  (137749,101), (167779,3), (197809,101), (227839,101), (257869,15), (287899,101), (317929,9), (347959,11),
  (377989,101), (408019,1), (438049,101), (468079,101), (498109,23), (19939,101), (49969,3), (79999,101),
  (110029,101), (140059,15), (170089,101), (200119,9), (230149,11), (260179,101), (290209,1), (320239,101),
  (350269,101), (380299,23), (410329,0), (440359,5), (470389,101), (500419,101), (26869,23), (56899,0),
  (86929,5), (116959,101), (146989,101), (177019,101), (207049,3), (237079,101), (267109,41), (297139,15),
  (327169,101), (357199,9), (387229,11), (417259,101), (447289,1), (477319,101), (507349,101), (2089,101),
  (32119,3), (62149,101), (92179,101), (122209,101), (152239,101), (182269,101), (212299,11), (242329,101),
  (272359,1), (302389,101), (332419,101), (362449,17), (392479,0), (422509,5), (452539,101), (482569,101),
  (4399,15), (34429,101), (64459,9), (94489,11), (124519,101), (154549,1), (184579,101), (214609,101),
  (244639,17), (274669,0), (304699,5), (334729,101), (364759,101), (394789,101), (424819,3), (454849,101),
  (484879,101), (6709,101), (36739,1), (66769,101), (96799,101), (126829,17), (156859,0), (186889,5),
  (216919,50), (246949,101), (276979,101), (307009,3), (337039,101), (367069,101), (397099,101), (427129,101),
  (457159,101), (487189,11), (9019,17), (39049,0), (69079,5), (99109,101), (129139,101), (159169,101),
  (189199,3), (219229,101), (249259,32), (279289,101), (309319,101), (339349,101), (369379,11), (399409,101),
  (429439,1), (459469,101), (489499,101), (15949,11), (45979,101), (76009,1), (106039,101), (136069,53),
  (166099,17), (196129,0), (226159,5), (256189,101), (286219,50), (316249,101), (346279,3), (376309,101),
  (406339,29), (436369,101), (466399,101), (496429,101), (20569,101), (50599,101), (80629,101), (110659,3),
  (140689,101), (170719,101), (200749,101), (230779,101), (260809,101), (290839,11), (320869,101), (350899,1),
  (380929,101), (410959,101), (440989,17), (471019,0), (501049,5), (22879,101), (52909,101), (82939,15),
  (112969,101), (142999,101), (173029,11), (203059,101), (233089,1), (263119,101), (293149,9), (323179,17),
  (353209,0), (383239,5), (413269,101), (443299,101), (473329,101), (503359,3), (27499,101), (57529,15),
  (87559,17), (117589,0), (147619,5), (177649,29), (207679,101), (237709,101), (267739,3), (297769,101)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_5188 : table17_5188.all (row188 510510)=true := by decide
private def table17_6188 : List (ℕ×ℕ) := [
  (327799,101), (357829,101), (387859,101), (417889,15), (447919,11), (477949,32), (507979,1)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17_6188 : table17_6188.all (row188 510510)=true := by decide
private def table17188 : List (ℕ×ℕ) := table17_0188 ++ table17_1188 ++ table17_2188 ++ table17_3188 ++ table17_4188 ++ table17_5188 ++ table17_6188
private theorem check17188 : table17188.all (row188 510510)=true := by
  simp only [table17188,List.all_append,check17_0188,check17_1188,check17_2188,check17_3188,check17_4188,check17_5188,check17_6188,Bool.and_self]
private def allow17188 : List ℕ := keep188 table17188
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover17188 : table17188.map Prod.fst=lift188 30030 17 allow13188 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem count17188 : allow17188.length=601 := by decide

/-- For every sufficiently large prime, all 101 upper-half sums imply
membership in the retained residue list modulo the full primorial. -/
theorem small_cover_sieve188 {p:ℕ}(hp:p.Prime)(hb:219 < p)(hs:SmallCover188 p):
    p%510510∈allow17188:=by
  obtain ⟨hTwo,hSix,hEight⟩:=quartet_small188 hp (by omega) hs
  have B:p%210∈base188:=by
    rcases quartet_residue hp (by omega) hTwo hSix hEight with E|E|E <;> simp[base188,E]
  have C:p%2310∈allow11188:=
    sieve_step188 (M:=210) (l:=11) hp hs hb (by decide) (by decide) (by decide) (by decide) B cover11188 check11188
  have D:p%30030∈allow13188:=
    sieve_step188 (M:=2310) (l:=13) hp hs hb (by decide) (by decide) (by decide) (by decide) C cover13188 check13188
  have E:p%510510∈allow17188:=
    sieve_step188 (M:=30030) (l:=17) hp hs hb (by decide) (by decide) (by decide) (by decide) D cover17188 check17188
  exact E

theorem goldbach_sieve188 {p:ℕ}(hp:p.Prime)(hb:219 < p)(hg:goldbachUpTo p):
    p%510510∈allow17188:=small_cover_sieve188 hp hb (cover_from_goldbach188 hp hb hg)

/-- The excluded residue classes have a missing upper-half sum at an
explicitly bounded distance, not just a failure of the full property. -/
theorem finite_gap_outside188 {p:ℕ}(hp:p.Prime)(hb:219 < p)(h:p%510510∉allow17188):
    ∃ t≤100,∀ a≤t,¬((p-2*a).Prime∧(p-2*(t-a)).Prime):=by
  by_contra hn
  have H:SmallCover188 p:=by
    intro t ht
    by_contra! E
    exact hn ⟨t,ht,fun a ha J=>E a ha J.1 J.2⟩
  exact h (small_cover_sieve188 hp hb H)

open Classical in
/-- Count Goldbach endpoints up to an arbitrary, not necessarily small, N. -/
private noncomputable def endpointCount188 (N:ℕ):ℕ:=
  ((Finset.range (N+1)).filter (fun p=> p.Prime∧goldbachUpTo p)).card

/-- Uniform finite counting bound, from the exact residue screen. -/
private theorem endpoint_count_generic188 (R:List ℕ)(hc:R.length=601)
    (hs:∀ p:ℕ,p.Prime → 219 < p → goldbachUpTo p → p % 510510 ∈ R) (N:ℕ):
    endpointCount188 N≤220+601*(N/510510+1):=by
  classical
  let S:Finset ℕ:=(Finset.range (N+1)).filter (fun p=> p.Prime∧goldbachUpTo p)
  let B:=S.filter (fun p=>219<p)
  let A:=S.filter (fun p=>¬219<p)
  let T:=R.toFinset ×ˢ Finset.range (N/510510+1)
  have hA:A.card≤220:=by
    calc
      A.card≤(Finset.range 220).card:=by
        apply Finset.card_le_card
        intro p hp
        have h:= (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      _=220:=Finset.card_range _
  let f:=fun p:ℕ=>(p%510510,p/510510)
  have hMap:∀ p∈B,f p∈T:=by
    intro p hp
    obtain ⟨hP,hBig⟩:=Finset.mem_filter.mp hp
    obtain ⟨hRange,hPrime,hGold⟩:=Finset.mem_filter.mp hP
    have H:=hs p hPrime hBig hGold
    have hN:p≤N:=by have J:=Finset.mem_range.mp hRange;omega
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr H,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hN))⟩
  have hInj:Set.InjOn f (↑B):=by
    intro p hp q hq h
    have E:=congrArg Prod.fst h
    have F:=congrArg Prod.snd h
    dsimp[f] at E F
    have P:=Nat.mod_add_div p 510510
    rw[E,F,Nat.mod_add_div] at P
    exact P.symm
  have hB:B.card≤T.card:=Finset.card_le_card_of_injOn f hMap hInj
  have hT:T.card≤601*(N/510510+1):=by
    dsimp[T]
    rw[Finset.card_product,Finset.card_range]
    have H:=List.toFinset_card_le R
    rw[hc] at H
    exact Nat.mul_le_mul_right _ H
  have hPart:=Finset.card_filter_add_card_filter_not (s:=S) (fun p=>219<p)
  change B.card+A.card=S.card at hPart
  change S.card≤220+601*(N/510510+1)
  omega

/-- The concrete certified list gives the explicit bound for all N. -/
theorem endpoint_count_bound188 (N:ℕ):
    endpointCount188 N≤220+601*(N/510510+1):=
  endpoint_count_generic188 allow17188 count17188
    (fun p hp hb hg=>goldbach_sieve188 hp hb hg) N

/-- A compact certificate stores the rejected deficit indices only.
The residue column is reconstructed from each exact list of base
residues, avoiding a long duplicated table of lifted values. -/
private theorem lift_append218 (M l : ℕ) (A B : List ℕ) :
    lift188 M l (A++B)=lift188 M l A++lift188 M l B := by
  simp [lift188,List.flatMap_append]

private theorem keep_append218 (A B : List (ℕ×ℕ)) :
    keep188 (A++B)=keep188 A++keep188 B := by
  simp [keep188,List.filter_append,List.map_append]

private def base19_0218 : List ℕ := [
  859, 90949, 120979, 211069, 241099, 331189, 391249, 451309, 123289, 213379
]

private def code19_0218 : List ℕ := [
  101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 56, 101, 1, 11, 0, 9, 101, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 42, 101, 1, 11, 0, 9, 5, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 101, 101, 0, 9, 101, 101, 101,
  101, 17, 56, 15, 101, 101, 5, 71, 3, 56, 101, 101, 1, 11, 11, 0, 9, 101, 101, 101,
  101, 17, 101, 15, 47, 101, 5, 71, 3, 101, 56, 101, 1, 1, 11, 0, 9, 101, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 101, 71, 101, 101, 17, 71, 15, 27,
  101, 5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 5, 101, 3, 101, 21, 101, 1, 11,
  0, 9, 101, 56, 101, 101, 17, 41, 15, 27
]

private def rows19_0218 : List (ℕ×ℕ) := (lift188 510510 19 base19_0218).zip code19_0218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_0218 : rows19_0218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_0218 : rows19_0218.map Prod.fst=lift188 510510 19 base19_0218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_0218 : (keep188 rows19_0218).length=93 := by decide

private def base19_1218 : List ℕ := [
  273439, 333499, 393559, 40129, 130219, 160249, 250339, 280369, 370459, 430519
]

private def code19_1218 : List ℕ := [
  27, 101, 5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 71, 101, 101, 17, 71, 15, 15,
  27, 101, 5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 71, 101, 101, 17, 71, 71, 15,
  27, 101, 5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 71, 101, 101, 17, 11, 0, 9,
  101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 101, 15, 101, 101,
  5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 65, 1, 11, 0, 9,
  101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 56, 101, 17, 101, 15, 101, 101,
  5, 101, 3, 101, 101, 68, 1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 1, 11, 0, 9,
  101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 56, 101, 101, 17, 101, 15, 44, 101,
  5, 71, 3, 41, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 17, 101, 15, 101, 101,
  5, 71, 3, 101, 41, 101, 1, 11, 0, 9
]

private def rows19_1218 : List (ℕ×ℕ) := (lift188 510510 19 base19_1218).zip code19_1218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_1218 : rows19_1218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_1218 : rows19_1218.map Prod.fst=lift188 510510 19 base19_1218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_1218 : (keep188 rows19_1218).length=88 := by decide

private def base19_2218 : List ℕ := [
  490579, 14719, 44749, 134839, 194899, 254959, 315019, 405109, 435139, 56299
]

private def code19_2218 : List ℕ := [
  9, 101, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 17,
  101, 15, 101, 42, 5, 101, 3, 77, 101, 101, 1, 11, 0, 9, 21, 77, 101, 101, 101, 101,
  1, 11, 0, 9, 21, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 21, 21, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 9, 21, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 101, 101, 5, 101, 3, 101, 101,
  101, 1, 11, 0, 9, 21, 101, 101, 101, 17, 101, 15, 11, 0, 9, 21, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 1, 11, 0, 9, 27, 101, 101, 101, 17,
  101, 15, 101, 101, 5, 101, 3, 101, 101, 101
]

private def rows19_2218 : List (ℕ×ℕ) := (lift188 510510 19 base19_2218).zip code19_2218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_2218 : rows19_2218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_2218 : rows19_2218.map Prod.fst=lift188 510510 19 base19_2218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_2218 : (keep188 rows19_2218).length=98 := by decide

private def base19_3218 : List ℕ := [
  116359, 176419, 236479, 326569, 356599, 446689, 476719, 33619, 93679, 183769
]

private def code19_3218 : List ℕ := [
  101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101,
  101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101,
  101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101,
  17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 27, 101, 3, 101, 101,
  101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 9, 27, 101, 101, 101,
  17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 101, 5, 101, 3, 101, 101,
  101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 5, 101, 3, 101, 21, 101, 1,
  11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 27, 101, 101, 5, 101, 3, 101, 21, 101, 1,
  11, 0, 9, 101, 101, 51, 101, 17, 101, 15, 27, 11, 0, 9, 101, 101, 101, 101, 17, 101,
  15, 27, 101, 5, 101, 3, 41, 21, 101, 1
]

private def rows19_3218 : List (ℕ×ℕ) := (lift188 510510 19 base19_3218).zip code19_3218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_3218 : rows19_3218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_3218 : rows19_3218.map Prod.fst=lift188 510510 19 base19_3218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_3218 : (keep188 rows19_3218).length=95 := by decide

private def base19_4218 : List ℕ := [
  213799, 333919, 424009, 484069, 95989, 216109, 306199, 366259, 426319, 486379
]

private def code19_4218 : List ℕ := [
  15, 27, 101, 5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 72, 101, 17, 101, 17,
  56, 15, 27, 101, 5, 101, 3, 56, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 21,
  101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 27, 101, 5, 101, 3, 3, 101, 21,
  101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 41, 15, 27, 101, 5, 101, 11, 0, 9, 101,
  101, 101, 101, 17, 41, 15, 27, 101, 5, 101, 3, 101, 21, 101, 1, 101, 1, 11, 0, 9,
  101, 56, 101, 101, 17, 41, 15, 27, 101, 5, 101, 3, 101, 21, 101, 17, 41, 15, 27, 101,
  5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 17, 41, 15, 27, 101,
  5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 17, 41, 15, 27, 101,
  5, 101, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 51, 101, 17, 41, 15, 27, 101,
  5, 101, 3, 101, 21, 101, 1, 11, 0, 9
]

private def rows19_4218 : List (ℕ×ℕ) := (lift188 510510 19 base19_4218).zip code19_4218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_4218 : rows19_4218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_4218 : rows19_4218.map Prod.fst=lift188 510510 19 base19_4218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_4218 : (keep188 rows19_4218).length=78 := by decide

private def base19_5218 : List ℕ := [
  72889, 132949, 223039, 253069, 463279, 33829, 63859, 153949, 183979, 274069
]

private def code19_5218 : List ℕ := [
  41, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 27, 101, 5, 101, 3, 3,
  41, 21, 101, 1, 11, 0, 9, 101, 101, 51, 101, 17, 101, 15, 27, 101, 5, 101, 101, 101,
  101, 101, 17, 101, 15, 27, 101, 5, 101, 3, 41, 21, 101, 1, 11, 0, 9, 5, 101, 3,
  41, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 17, 101, 15, 27, 101, 1, 11, 0, 9,
  101, 101, 101, 101, 17, 101, 15, 27, 101, 5, 101, 3, 41, 21, 101, 101, 5, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 17, 101, 15, 101, 0, 9, 21, 101, 101, 101,
  17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 15, 101, 101, 5, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 17, 101, 1, 11, 0, 9, 21, 101, 101, 101,
  17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 21, 101, 101, 101
]

private def rows19_5218 : List (ℕ×ℕ) := (lift188 510510 19 base19_5218).zip code19_5218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_5218 : rows19_5218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_5218 : rows19_5218.map Prod.fst=lift188 510510 19 base19_5218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_5218 : (keep188 rows19_5218).length=89 := by decide

private def base19_6218 : List ℕ := [
  334129, 394189, 454249, 75409, 105439, 195529, 255589, 315649, 375709, 465799
]

private def code19_6218 : List ℕ := [
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101,
  101, 17, 101, 15, 101, 42, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 21, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 5, 101, 3, 101,
  101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 0, 9, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 11, 0, 9, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 1, 11, 0, 9, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 101, 1, 11, 0, 9, 27, 101, 101,
  101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3,
  101, 101, 101, 1, 11, 0, 9, 27, 101, 101
]

private def rows19_6218 : List (ℕ×ℕ) := (lift188 510510 19 base19_6218).zip code19_6218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_6218 : rows19_6218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_6218 : rows19_6218.map Prod.fst=lift188 510510 19 base19_6218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_6218 : (keep188 rows19_6218).length=99 := by decide

private def base19_7218 : List ℕ := [
  495829, 19969, 80029, 140089, 230179, 260209, 350299, 380329, 470419, 59239
]

private def code19_7218 : List ℕ := [
  101, 101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 0,
  9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 11, 0,
  9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 42, 101, 1, 1, 11, 0,
  9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 17, 101, 15, 101,
  101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 1, 11, 0,
  9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 17, 101, 15, 101,
  101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 27, 101, 3, 101, 101, 101, 1, 11, 0,
  9, 27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 27, 101, 101, 101, 17, 101, 15, 101,
  101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 17, 101, 15, 101, 101, 5,
  101, 3, 101, 41, 101, 1, 11, 0, 9, 27
]

private def rows19_7218 : List (ℕ×ℕ) := (lift188 510510 19 base19_7218).zip code19_7218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_7218 : rows19_7218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_7218 : rows19_7218.map Prod.fst=lift188 510510 19 base19_7218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_7218 : (keep188 rows19_7218).length=98 := by decide

private def base19_8218 : List ℕ := [
  119299, 179359, 269449, 299479, 389569, 419599, 509689, 109, 30139, 90199
]

private def code19_8218 : List ℕ := [
  27, 101, 101, 101, 17, 101, 15, 83, 101, 5, 101, 3, 101, 83, 101, 1, 11, 0, 9, 9,
  27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 11, 0, 101, 101,
  5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 15, 11, 0, 9,
  27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 101, 101, 1, 101, 15, 101, 101,
  5, 101, 3, 101, 101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 17, 101, 1, 11, 0, 9,
  27, 101, 101, 101, 17, 101, 15, 101, 101, 5, 101, 3, 101, 56, 101, 17, 101, 15, 101, 101,
  5, 101, 3, 41, 101, 101, 1, 11, 0, 9, 27, 101, 101, 101, 101, 9, 15, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 1, 11, 0, 101, 33,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 3, 101, 27, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17
]

private def rows19_8218 : List (ℕ×ℕ) := (lift188 510510 19 base19_8218).zip code19_8218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_8218 : rows19_8218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_8218 : rows19_8218.map Prod.fst=lift188 510510 19 base19_8218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_8218 : (keep188 rows19_8218).length=97 := by decide

private def base19_9218 : List ℕ := [
  120229, 180289, 270379, 330439, 360469, 480589, 2419, 62479, 152569, 212629
]

private def code19_9218 : List ℕ := [
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 11, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 101, 1, 11, 0, 101,
  101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 3, 101, 101, 101, 1, 11,
  0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 17, 3, 101, 101, 101, 1, 11,
  0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 101, 33, 101, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 0, 101, 33, 101, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11
]

private def rows19_9218 : List (ℕ×ℕ) := (lift188 510510 19 base19_9218).zip code19_9218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_9218 : rows19_9218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_9218 : rows19_9218.map Prod.fst=lift188 510510 19 base19_9218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_9218 : (keep188 rows19_9218).length=106 := by decide

private def base19_10218 : List ℕ := [
  242659, 362779, 392809, 422839, 482899, 34759, 94819, 124849, 244969, 274999
]

private def code19_10218 : List ℕ := [
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 9,
  15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1,
  11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 33, 101, 101, 5, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 33, 5, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 0, 101, 101, 101, 101, 101, 101,
  9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 1, 11, 0, 101, 101, 101, 101, 101,
  101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101
]

private def rows19_10218 : List (ℕ×ℕ) := (lift188 510510 19 base19_10218).zip code19_10218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_10218 : rows19_10218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_10218 : rows19_10218.map Prod.fst=lift188 510510 19 base19_10218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_10218 : (keep188 rows19_10218).length=99 := by decide

private def base19_11218 : List ℕ := [
  365089, 395119, 455179, 11659, 41689, 101749, 191839, 251899, 281929, 402049
]

private def code19_11218 : List ℕ := [
  24, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101,
  101, 9, 15, 101, 33, 5, 17, 3, 101, 41, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101,
  101, 9, 15, 101, 33, 5, 17, 3, 101, 22, 101, 1, 11, 0, 32, 101, 101, 9, 15, 101,
  101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 1, 11, 0,
  29, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 9, 15, 101,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9, 15, 101,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 17, 3, 101, 101, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 101, 5, 17, 3, 101, 101, 101, 1, 11,
  0, 101, 101, 101, 101, 101, 101, 9, 15, 101
]

private def rows19_11218 : List (ℕ×ℕ) := (lift188 510510 19 base19_11218).zip code19_11218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_11218 : rows19_11218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_11218 : rows19_11218.map Prod.fst=lift188 510510 19 base19_11218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_11218 : (keep188 rows19_11218).length=101 := by decide

private def base19_12218 : List ℕ := [
  432079, 462109, 16279, 46309, 166429, 196459, 226489, 316579, 376639, 466729
]

private def code19_12218 : List ℕ := [
  0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 45,
  101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 3, 101, 101,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 5, 17, 3, 35,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 101, 101, 101, 101, 101,
  101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 27, 11, 0, 101, 101, 101, 101, 101,
  101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 1, 11, 0, 101, 22, 101, 101, 101,
  101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101
]

private def rows19_12218 : List (ℕ×ℕ) := (lift188 510510 19 base19_12218).zip code19_12218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_12218 : rows19_12218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_12218 : rows19_12218.map Prod.fst=lift188 510510 19 base19_12218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_12218 : (keep188 rows19_12218).length=97 := by decide

private def base19_13218 : List ℕ := [
  87889, 117919, 147949, 208009, 238039, 298099, 388189, 448249, 478279, 63319
]

private def code19_13218 : List ℕ := [
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101,
  27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 17, 3, 101, 27,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 5, 17, 3, 101, 27,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 0, 101, 63, 101, 101, 63,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 11, 0, 101, 101, 101, 101, 45,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 15, 101, 101, 5, 17, 3, 101, 27,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 24, 101,
  1, 11, 0, 41, 101, 101, 101, 101, 101, 9
]

private def rows19_13218 : List (ℕ×ℕ) := (lift188 510510 19 base19_13218).zip code19_13218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_13218 : rows19_13218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_13218 : rows19_13218.map Prod.fst=lift188 510510 19 base19_13218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_13218 : (keep188 rows19_13218).length=94 := by decide

private def base19_14218 : List ℕ := [
  123379, 153409, 273529, 303559, 393649, 423679, 483739, 5569, 35599, 155719
]

private def code19_14218 : List ℕ := [
  9, 15, 101, 33, 5, 17, 3, 101, 24, 101, 1, 11, 0, 101, 101, 101, 101, 45, 101, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 24, 101, 24,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101,
  9, 15, 101, 33, 5, 17, 3, 101, 24, 101, 1, 11, 0, 101, 101, 101, 17, 3, 101, 24,
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 101, 101, 101, 101, 101,
  9, 15, 101, 33, 5, 17, 3, 41, 24, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 57,
  9, 15, 101, 33, 5, 17, 3, 101, 22, 101, 1, 11, 0, 1, 11, 0, 101, 101, 101, 101,
  101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101
]

private def rows19_14218 : List (ℕ×ℕ) := (lift188 510510 19 base19_14218).zip code19_14218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_14218 : rows19_14218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_14218 : rows19_14218.map Prod.fst=lift188 510510 19 base19_14218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_14218 : (keep188 rows19_14218).length=90 := by decide

private def base19_15218 : List ℕ := [
  185749, 275839, 305869, 365929, 456019, 40219, 130309, 220399, 280459, 310489
]

private def code19_15218 : List ℕ := [
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101,
  101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 24, 101, 1, 11, 0, 101, 101, 17, 3,
  41, 101, 101, 1, 11, 0, 101, 101, 101, 51, 101, 101, 9, 15, 101, 33, 5, 5, 17, 3,
  101, 22, 101, 1, 11, 0, 101, 101, 101, 101, 51, 101, 9, 15, 101, 33, 0, 41, 101, 101,
  101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101, 101, 9, 15,
  101, 33, 5, 17, 3, 101, 24, 101, 1, 11, 0, 41, 101, 101, 17, 3, 101, 22, 101, 1,
  11, 0, 32, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 41, 101, 101, 101, 101, 101, 9,
  15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 0, 0, 41, 101, 101, 101, 101, 101, 9,
  15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 101, 33, 5, 17, 3, 101, 101, 101, 1,
  11, 0, 41, 101, 101, 101, 101, 101, 9, 15
]

private def rows19_15218 : List (ℕ×ℕ) := (lift188 510510 19 base19_15218).zip code19_15218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_15218 : rows19_15218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_15218 : rows19_15218.map Prod.fst=lift188 510510 19 base19_15218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_15218 : (keep188 rows19_15218).length=87 := by decide

private def base19_16218 : List ℕ := [
  430609, 460639, 77179, 107209, 197299, 227329, 287389, 377479, 437539, 467569
]

private def code19_16218 : List ℕ := [
  9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 0, 41, 101, 101, 101, 101, 101, 101,
  1, 11, 0, 41, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 15, 101, 33,
  5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 24, 101, 9, 15, 101, 33,
  5, 17, 3, 41, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33,
  5, 17, 3, 101, 22, 101, 1, 11, 0, 29, 101, 101, 101, 3, 101, 101, 101, 1, 11, 0,
  41, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 17, 3, 101, 101, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 101, 101, 101, 101, 101, 9, 15, 101, 33,
  5, 17, 3, 101, 101, 101, 1, 11, 0, 101
]

private def rows19_16218 : List (ℕ×ℕ) := (lift188 510510 19 base19_16218).zip code19_16218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_16218 : rows19_16218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_16218 : rows19_16218.map Prod.fst=lift188 510510 19 base19_16218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_16218 : (keep188 rows19_16218).length=93 := by decide

private def base19_17218 : List ℕ := [
  141859, 201919, 231949, 352069, 382099, 502219, 5989, 66049, 156139, 216199
]

private def code19_17218 : List ℕ := [
  101, 101, 101, 1, 11, 0, 41, 101, 101, 101, 101, 101, 9, 15, 24, 33, 5, 17, 3, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 42, 45, 101, 9, 15, 24, 33, 5, 17, 101, 101,
  101, 101, 9, 15, 24, 33, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101,
  101, 101, 101, 9, 15, 24, 33, 5, 17, 3, 35, 101, 101, 1, 11, 0, 33, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 24, 15, 24, 33, 5, 17,
  3, 41, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 27, 101, 1, 11, 0, 101,
  101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 32, 101, 27, 101, 1, 11, 0, 101,
  101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 9, 15, 101, 101,
  5, 17, 3, 101, 27, 101, 1, 11, 0, 32, 101, 101, 101, 101, 45, 101, 9, 15, 101, 101,
  5, 17, 3, 101, 27, 101, 1, 11, 0, 101
]

private def rows19_17218 : List (ℕ×ℕ) := (lift188 510510 19 base19_17218).zip code19_17218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_17218 : rows19_17218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_17218 : rows19_17218.map Prod.fst=lift188 510510 19 base19_17218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_17218 : (keep188 rows19_17218).length=86 := by decide

private def base19_18218 : List ℕ := [
  246229, 366349, 396379, 426409, 486469, 38329, 98389, 128419, 248539, 278569
]

private def code19_18218 : List ℕ := [
  5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 101,
  101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 9, 15, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 15, 101, 101,
  5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 9, 15, 101, 101,
  5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 3, 101, 101, 101, 1,
  11, 0, 32, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 101, 101, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 0, 29, 101, 101, 101, 101, 101, 9,
  15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101, 5, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15
]

private def rows19_18218 : List (ℕ×ℕ) := (lift188 510510 19 base19_18218).zip code19_18218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_18218 : rows19_18218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_18218 : rows19_18218.map Prod.fst=lift188 510510 19 base19_18218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_18218 : (keep188 rows19_18218).length=101 := by decide

private def base19_19218 : List ℕ := [
  308599, 368659, 398689, 458749, 10609, 130729, 160759, 190789, 250849, 280879
]

private def code19_19218 : List ℕ := [
  11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 9, 15,
  101, 101, 5, 17, 3, 32, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 29, 33, 101, 101, 101, 101, 9, 15, 101, 0, 101, 33, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101, 5, 17, 3, 101, 101,
  101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 15, 101, 101, 5, 17, 3, 101, 27,
  101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 1, 11, 0, 101, 33, 101, 101, 101, 101,
  9, 15, 101, 101, 5, 17, 3, 32, 101, 101
]

private def rows19_19218 : List (ℕ×ℕ) := (lift188 510510 19 base19_19218).zip code19_19218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_19218 : rows19_19218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_19218 : rows19_19218.map Prod.fst=lift188 510510 19 base19_19218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_19218 : (keep188 rows19_19218).length=98 := by decide

private def base19_20218 : List ℕ := [
  340939, 431029, 491089, 12919, 42949, 133039, 223129, 313219, 373279, 403309
]

private def code19_20218 : List ℕ := [
  101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 33, 101, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 29, 101, 101,
  101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 22, 101, 1, 11, 0, 33, 5, 17, 3,
  101, 22, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 9, 15, 101, 11, 0, 32, 101, 101,
  101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 22, 101, 1, 9, 15, 101, 33, 5, 17,
  3, 101, 22, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 22, 101, 1, 11, 0, 32, 101,
  101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 22, 101, 1, 11, 0, 32, 101,
  101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 9, 15, 101, 33, 5, 17,
  3, 101, 22, 101, 1, 11, 0, 32, 101, 101
]

private def rows19_20218 : List (ℕ×ℕ) := (lift188 510510 19 base19_20218).zip code19_20218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_20218 : rows19_20218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_20218 : rows19_20218.map Prod.fst=lift188 510510 19 base19_20218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_20218 : (keep188 rows19_20218).length=85 := by decide

private def base19_21218 : List ℕ := [
  19849, 49879, 169999, 200029, 230059, 290119, 380209, 470299, 84529, 144589
]

private def code19_21218 : List ℕ := [
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 29, 101, 101, 101, 101, 101,
  101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 3, 101,
  101, 101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 29, 101, 17, 3, 101, 101,
  101, 1, 11, 0, 29, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 5, 17, 3, 101, 27,
  101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 9, 15, 101, 101, 0, 29, 101, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 15, 101, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 9, 22, 101, 101, 101, 101, 9, 15, 27,
  101, 5, 17, 3, 32, 101, 101, 1, 11, 0, 101, 101, 22, 101, 101, 101, 101, 9, 15, 27,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0
]

private def rows19_21218 : List (ℕ×ℕ) := (lift188 510510 19 base19_21218).zip code19_21218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_21218 : rows19_21218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_21218 : rows19_21218.map Prod.fst=lift188 510510 19 base19_21218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_21218 : (keep188 rows19_21218).length=95 := by decide

private def base19_22218 : List ℕ := [
  234679, 294739, 324769, 444889, 474919, 504949, 8719, 68779, 98809, 158869
]

private def code19_22218 : List ℕ := [
  27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 22, 101, 101, 101, 101, 9, 15, 15,
  27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 22, 101, 101, 45, 101, 9, 1, 11,
  0, 101, 22, 47, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 101, 101, 1,
  11, 0, 29, 22, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 35, 101, 101, 9, 15,
  27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 22, 101, 101, 101, 101, 101, 1, 11,
  0, 101, 22, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 33, 101, 101, 101, 101, 9,
  15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9,
  15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 5, 17, 3, 101, 27, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 101, 5, 17, 3, 101, 27, 101, 1,
  11, 0, 32, 101, 101, 101, 101, 101, 9, 15
]

private def rows19_22218 : List (ℕ×ℕ) := (lift188 510510 19 base19_22218).zip code19_22218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_22218 : rows19_22218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_22218 : rows19_22218.map Prod.fst=lift188 510510 19 base19_22218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_22218 : (keep188 rows19_22218).length=87 := by decide

private def base19_23218 : List ℕ := [
  248959, 309019, 339049, 459169, 489199, 41059, 131149, 191209, 221239, 341359
]

private def code19_23218 : List ℕ := [
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 101,
  1, 11, 0, 101, 101, 101, 101, 45, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 9,
  15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101,
  9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 3, 101, 27, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 0, 32, 101, 101, 101,
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 15, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 9, 15, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101,
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 9, 15, 101, 101, 5, 17, 3
]

private def rows19_23218 : List (ℕ×ℕ) := (lift188 510510 19 base19_23218).zip code19_23218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_23218 : rows19_23218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_23218 : rows19_23218.map Prod.fst=lift188 510510 19 base19_23218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_23218 : (keep188 rows19_23218).length=103 := by decide

private def base19_24218 : List ℕ := [
  371389, 401419, 461479, 491509, 13339, 73399, 103429, 223549, 253579, 283609
]

private def code19_24218 : List ℕ := [
  101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 3,
  101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 17, 3,
  101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 101, 101, 101,
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 41, 101, 1, 11, 0, 101, 11, 0, 101, 33,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 1, 11, 0, 101, 33,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15, 101, 101, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1, 11, 0, 101, 33,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15, 101, 101, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 101, 33, 101
]

private def rows19_24218 : List (ℕ×ℕ) := (lift188 510510 19 base19_24218).zip code19_24218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_24218 : rows19_24218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_24218 : rows19_24218.map Prod.fst=lift188 510510 19 base19_24218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_24218 : (keep188 rows19_24218).length=101 := by decide

private def base19_25218 : List ℕ := [
  343669, 373699, 433759, 105739, 135769, 225859, 255889, 315949, 406039, 466099
]

private def code19_25218 : List ℕ := [
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 101, 33, 17,
  3, 101, 41, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 32, 33, 101, 101, 101, 101, 9, 15, 101, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 9, 15,
  101, 33, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 3, 101, 24, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 101, 101, 101, 101, 9, 15,
  101, 33, 5, 17, 3, 101, 41, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9, 15,
  101, 33, 5, 17, 3, 101, 22, 101, 1, 11, 0, 32, 33, 5, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 33, 5, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15
]

private def rows19_25218 : List (ℕ×ℕ) := (lift188 510510 19 base19_25218).zip code19_25218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_25218 : rows19_25218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_25218 : rows19_25218.map Prod.fst=lift188 510510 19 base19_25218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_25218 : (keep188 rows19_25218).length=93 := by decide

private def base19_26218 : List ℕ := [
  496129, 52609, 112669, 142699, 262819, 292849, 322879, 382939, 412969, 473029
]

private def code19_26218 : List ℕ := [
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 33, 5, 17, 3, 101, 101, 101, 1, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 15, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15, 101, 101, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17,
  3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 41, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 1, 11, 0, 29, 101, 101,
  101, 101, 101, 9, 15, 101, 101, 5, 17, 3
]

private def rows19_26218 : List (ℕ×ℕ) := (lift188 510510 19 base19_26218).zip code19_26218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_26218 : rows19_26218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_26218 : rows19_26218.map Prod.fst=lift188 510510 19 base19_26218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_26218 : (keep188 rows19_26218).length=105 := by decide

private def base19_27218 : List ℕ := [
  57229, 87259, 177349, 237409, 327499, 387559, 417589, 34849, 64879, 94909
]

private def code19_27218 : List ℕ := [
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 15,
  27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 101, 41, 101, 101, 1,
  11, 0, 32, 22, 101, 101, 101, 101, 9, 15, 27, 101, 5, 17, 3, 75, 101, 101, 101, 9,
  15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 45, 101, 9,
  15, 27, 101, 5, 17, 3, 75, 101, 101, 1, 11, 0, 101, 101, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 101, 1, 11, 0, 9, 27, 101,
  101, 101, 29, 101, 15, 101, 101, 5, 23, 3, 41, 42, 101, 101, 15, 101, 101, 5, 23, 3,
  101, 42, 101, 1, 11, 0, 9, 27, 101, 101, 101, 42, 101, 1, 11, 0, 9, 27, 101, 101,
  101, 101, 29, 15, 101, 101, 5, 17, 3, 32
]

private def rows19_27218 : List (ℕ×ℕ) := (lift188 510510 19 base19_27218).zip code19_27218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_27218 : rows19_27218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_27218 : rows19_27218.map Prod.fst=lift188 510510 19 base19_27218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_27218 : (keep188 rows19_27218).length=86 := by decide

private def base19_28218 : List ℕ := [
  154969, 184999, 245059, 275089, 335149, 395209, 9439, 39469, 99529, 159589
]

private def code19_28218 : List ℕ := [
  101, 42, 101, 1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101,
  101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 42, 101, 1, 11, 0, 9, 27, 101, 101, 101,
  101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 42, 101, 1, 11, 0, 9, 27, 23, 3, 101,
  42, 101, 1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 5, 5, 23, 3, 101,
  42, 101, 1, 11, 0, 9, 27, 101, 57, 101, 32, 41, 15, 101, 101, 101, 5, 23, 3, 101,
  42, 101, 1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 101, 101, 101, 15, 101,
  101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 3, 101, 101, 101, 1, 11, 0,
  9, 101, 101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 23, 3, 101, 57, 101, 1, 11, 0,
  9, 101, 101, 57, 101, 32, 41, 15, 101, 101, 5, 5, 23, 3, 101, 101, 101, 1, 11, 0,
  9, 101, 101, 101, 101, 101, 101, 15, 101, 101
]

private def rows19_28218 : List (ℕ×ℕ) := (lift188 510510 19 base19_28218).zip code19_28218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_28218 : rows19_28218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_28218 : rows19_28218.map Prod.fst=lift188 510510 19 base19_28218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_28218 : (keep188 rows19_28218).length=91 := by decide

private def base19_29218 : List ℕ := [
  309739, 339769, 369799, 429859, 459889, 41779, 221959, 342079, 402139, 432169
]

private def code19_29218 : List ℕ := [
  11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 101, 101, 5, 23, 3, 41, 101, 101, 1, 15,
  101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 1, 11,
  0, 9, 101, 101, 101, 101, 101, 29, 15, 101, 101, 5, 17, 3, 32, 101, 101, 101, 1, 11,
  0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 42, 101, 101, 15, 101,
  101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 101, 101, 32,
  41, 15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 9, 11, 0, 9, 101, 101, 101,
  101, 32, 41, 15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 101, 1, 11, 0, 9, 101, 101,
  101, 101, 32, 41, 15, 27, 101, 5, 23, 3, 101, 21, 21, 101, 1, 11, 0, 9, 101, 101,
  101, 101, 32, 41, 15, 27, 101, 5, 23, 3, 101, 101, 32, 41, 15, 27, 101, 5, 23, 3,
  101, 21, 101, 1, 11, 0, 9, 101, 101, 101
]

private def rows19_29218 : List (ℕ×ℕ) := (lift188 510510 19 base19_29218).zip code19_29218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_29218 : rows19_29218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_29218 : rows19_29218.map Prod.fst=lift188 510510 19 base19_29218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_29218 : (keep188 rows19_29218).length=84 := by decide

private def base19_30218 : List ℕ := [
  492229, 48709, 78739, 198859, 349009, 379039, 469129, 499159, 143419, 173449
]

private def code19_30218 : List ℕ := [
  57, 101, 32, 41, 15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101,
  15, 101, 101, 5, 23, 3, 41, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 29, 101, 1,
  11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 101, 101, 5, 23, 3, 41, 101, 41, 101, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 101,
  29, 101, 15, 101, 101, 5, 23, 3, 41, 101, 101, 1, 11, 0, 9, 5, 23, 3, 41, 101,
  101, 1, 11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 101, 101, 0, 9, 27, 101, 101, 101,
  29, 101, 15, 101, 101, 5, 23, 3, 41, 42, 101, 1, 11, 101, 101, 5, 23, 3, 41, 101,
  101, 1, 11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 23, 3, 101, 101, 101, 1, 11, 0,
  9, 21, 101, 101, 101, 101, 38, 15, 42, 101, 5, 21, 101, 101, 101, 101, 29, 15, 42, 101,
  5, 17, 3, 32, 101, 101, 1, 11, 0, 9
]

private def rows19_30218 : List (ℕ×ℕ) := (lift188 510510 19 base19_30218).zip code19_30218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_30218 : rows19_30218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_30218 : rows19_30218.map Prod.fst=lift188 510510 19 base19_30218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_30218 : (keep188 rows19_30218).length=82 := by decide

private def base19_31218 : List ℕ := [
  263539, 323599, 353629, 473749, 25609, 55639, 115699, 145729, 205789, 235819
]

private def code19_31218 : List ℕ := [
  101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 101, 38, 15, 42, 37,
  101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 101, 38, 15, 11, 0,
  9, 21, 101, 101, 101, 101, 38, 15, 42, 101, 5, 23, 3, 101, 101, 101, 1, 101, 1, 11,
  0, 9, 21, 101, 101, 101, 101, 38, 15, 42, 101, 5, 23, 3, 101, 101, 101, 101, 101, 101,
  101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 17, 3, 32, 101, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 101, 29, 15, 101, 101, 5, 5, 23, 3, 101, 42, 101,
  1, 11, 0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 9, 101, 101, 101, 101, 101, 101,
  15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 0, 9, 101, 101, 101, 101, 101, 101,
  15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 101, 101, 5, 23, 3, 101, 101, 101, 1,
  11, 0, 9, 101, 101, 101, 101, 101, 101, 15
]

private def rows19_31218 : List (ℕ×ℕ) := (lift188 510510 19 base19_31218).zip code19_31218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_31218 : rows19_31218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_31218 : rows19_31218.map Prod.fst=lift188 510510 19 base19_31218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_31218 : (keep188 rows19_31218).length=94 := by decide

private def base19_32218 : List ℕ := [
  295879, 355939, 506089, 2929, 32959, 62989, 153079, 213139, 363289, 393319
]

private def code19_32218 : List ℕ := [
  15, 101, 101, 5, 23, 3, 101, 57, 101, 1, 11, 0, 9, 101, 101, 57, 101, 32, 41, 101,
  15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 41, 101,
  101, 1, 11, 0, 9, 101, 101, 101, 101, 29, 101, 15, 101, 101, 5, 23, 3, 101, 1, 11,
  0, 15, 101, 101, 101, 101, 101, 15, 101, 101, 101, 5, 23, 3, 101, 21, 101, 15, 101, 53,
  101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 15, 101, 101, 101, 101, 21, 36, 1, 11, 0,
  15, 101, 101, 101, 101, 101, 15, 101, 101, 101, 5, 23, 3, 101, 57, 101, 32, 15, 101, 101,
  101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 101, 15, 101, 101,
  101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 15, 101, 101, 5, 23, 3, 41, 21, 101, 1,
  11, 0, 15, 101, 101, 101, 101, 29, 15, 38, 28, 0, 15, 101, 101, 101, 101, 101, 15, 101,
  101, 101, 5, 23, 3, 101, 21, 101, 1, 11
]

private def rows19_32218 : List (ℕ×ℕ) := (lift188 510510 19 base19_32218).zip code19_32218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_32218 : rows19_32218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_32218 : rows19_32218.map Prod.fst=lift188 510510 19 base19_32218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_32218 : (keep188 rows19_32218).length=89 := by decide

private def base19_33218 : List ℕ := [
  423349, 483409, 7549, 127669, 157699, 187729, 247789, 277819, 307849, 337879
]

private def code19_33218 : List ℕ := [
  101, 101, 5, 17, 3, 32, 21, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 101,
  101, 101, 5, 23, 3, 101, 21, 33, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 3, 101,
  24, 33, 1, 11, 0, 101, 101, 101, 57, 101, 101, 9, 15, 101, 101, 5, 23, 5, 23, 3,
  101, 27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101, 101, 101, 101, 101, 101, 101,
  101, 101, 27, 101, 101, 101, 5, 23, 3, 101, 27, 33, 1, 11, 0, 101, 5, 17, 3, 101,
  27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101, 101, 101, 101, 5, 23, 3, 101,
  27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101, 11, 0, 101, 101, 101, 101, 101,
  101, 27, 101, 101, 101, 5, 23, 3, 101, 27, 33, 1, 101, 101, 101, 5, 23, 3, 101, 21,
  33, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 1, 11, 0, 57, 101, 101, 101, 101, 101,
  27, 101, 101, 101, 5, 23, 3, 101, 27, 33
]

private def rows19_33218 : List (ℕ×ℕ) := (lift188 510510 19 base19_33218).zip code19_33218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_33218 : rows19_33218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_33218 : rows19_33218.map Prod.fst=lift188 510510 19 base19_33218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_33218 : (keep188 rows19_33218).length=94 := by decide

private def base19_34218 : List ℕ := [
  427969, 488029, 9859, 39889, 69919, 129979, 160009, 310159, 370219, 400249
]

private def code19_34218 : List ℕ := [
  101, 27, 101, 101, 101, 5, 23, 3, 101, 27, 33, 1, 11, 0, 101, 101, 101, 57, 101, 101,
  101, 27, 101, 101, 101, 5, 23, 3, 101, 27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101,
  57, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 57, 33, 1, 11, 0, 101, 5, 23, 3,
  101, 57, 33, 1, 11, 0, 101, 101, 101, 57, 101, 101, 9, 15, 101, 101, 101, 101, 101, 57,
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 22, 33, 1, 11, 0, 0, 101, 101, 101, 57,
  48, 101, 9, 15, 101, 101, 5, 23, 3, 101, 24, 33, 1, 11, 48, 101, 5, 23, 3, 101,
  57, 33, 1, 11, 0, 101, 101, 101, 57, 101, 101, 9, 15, 33, 1, 11, 0, 101, 101, 101,
  57, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 57, 57, 33, 1, 11, 0, 101, 101, 101,
  57, 101, 101, 9, 15, 54, 101, 5, 23, 3, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3,
  101, 57, 33, 1, 11, 0, 101, 101, 101, 57
]

private def rows19_34218 : List (ℕ×ℕ) := (lift188 510510 19 base19_34218).zip code19_34218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_34218 : rows19_34218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_34218 : rows19_34218.map Prod.fst=lift188 510510 19 base19_34218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_34218 : (keep188 rows19_34218).length=80 := by decide

private def base19_35218 : List ℕ := [
  12169, 42199, 72229, 102259, 132289, 192349, 252409, 282439, 402559, 432589
]

private def code19_35218 : List ℕ := [
  101, 5, 23, 3, 101, 27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101, 101, 0,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 101, 101,
  5, 23, 3, 101, 21, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 11, 0, 57,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 15, 27, 101, 5,
  23, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5,
  23, 3, 101, 57, 101, 1, 11, 0, 101, 101, 101, 57, 101, 101, 101, 101, 101, 101, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 57, 33, 1, 11, 0, 101, 101,
  101, 57, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 3, 101, 101, 101, 1, 11, 0, 101,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 101, 101, 101, 101, 101, 101, 101, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 101
]

private def rows19_35218 : List (ℕ×ℕ) := (lift188 510510 19 base19_35218).zip code19_35218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_35218 : rows19_35218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_35218 : rows19_35218.map Prod.fst=lift188 510510 19 base19_35218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_35218 : (keep188 rows19_35218).length=112 := by decide

private def base19_36218 : List ℕ := [
  462619, 14479, 74539, 134599, 164629, 284749, 314779, 344809, 404869, 434899
]

private def code19_36218 : List ℕ := [
  17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 11,
  0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 1, 11,
  0, 101, 101, 101, 57, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 57, 101, 101, 1, 11,
  0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 9, 15, 101,
  101, 5, 23, 3, 101, 57, 33, 1, 11, 0, 101, 101, 101, 57, 101, 101, 101, 101, 101, 35,
  101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 41, 101, 101, 3, 101, 101, 101, 1, 11,
  0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 101, 101, 101, 101, 101, 101, 101,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 101, 27, 101, 101,
  101, 5, 23, 3, 101, 27, 33, 1, 11, 0, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 32, 41, 101, 101, 101
]

private def rows19_36218 : List (ℕ×ℕ) := (lift188 510510 19 base19_36218).zip code19_36218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_36218 : rows19_36218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_36218 : rows19_36218.map Prod.fst=lift188 510510 19 base19_36218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_36218 : (keep188 rows19_36218).length=111 := by decide

private def base19_37218 : List ℕ := [
  464929, 494959, 51439, 81469, 111499, 141529, 171559, 231619, 291679, 321709
]

private def code19_37218 : List ℕ := [
  15, 101, 101, 101, 101, 101, 15, 101, 101, 101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 57, 101, 101, 101, 101, 101, 101, 101, 101, 3, 101,
  27, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101, 101, 101, 5, 23, 101, 101, 101,
  29, 101, 38, 101, 101, 5, 23, 3, 41, 101, 101, 1, 11, 0, 101, 101, 23, 3, 101, 21,
  101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 53, 101, 5, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 57, 5, 23, 3, 101, 21, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 101, 5, 23, 3, 101, 57, 101,
  1, 11, 0, 41, 101, 101, 57, 101, 101, 101, 35, 101, 101, 101, 5, 23, 3, 101, 101, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 11, 0, 101, 101, 101, 57, 101, 101, 9,
  15, 101, 101, 5, 23, 3, 101, 57, 33, 1
]

private def rows19_37218 : List (ℕ×ℕ) := (lift188 510510 19 base19_37218).zip code19_37218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_37218 : rows19_37218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_37218 : rows19_37218.map Prod.fst=lift188 510510 19 base19_37218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_37218 : (keep188 rows19_37218).length=102 := by decide

private def base19_38218 : List ℕ := [
  441829, 471859, 501889, 56059, 206209, 236239, 266269, 356359, 416419, 88399
]

private def code19_38218 : List ℕ := [
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101,
  101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101,
  1, 11, 0, 29, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17, 3, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 57, 101, 101, 42, 101, 101, 21, 21, 27, 1, 11, 0, 38,
  101, 101, 101, 101, 101, 21, 21, 27, 101, 5, 23, 3, 35, 101, 101, 21, 21, 27, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 57, 101, 101, 101, 101, 101, 101, 1, 11, 0, 22, 101,
  101, 101, 101, 101, 21, 21, 27, 101, 5, 17, 3, 101, 101, 101, 101, 21, 21, 27, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 57, 101, 101, 101, 101, 101, 101, 21, 21, 27, 101, 5,
  23, 3, 101, 101, 36, 1, 11, 0, 57, 101, 101, 15, 27, 101, 5, 23, 3, 101, 21, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 101, 101
]

private def rows19_38218 : List (ℕ×ℕ) := (lift188 510510 19 base19_38218).zip code19_38218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_38218 : rows19_38218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_38218 : rows19_38218.map Prod.fst=lift188 510510 19 base19_38218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_38218 : (keep188 rows19_38218).length=98 := by decide

private def base19_39218 : List ℕ := [
  118429, 148459, 238549, 298609, 328639, 388699, 448759, 31069, 181219, 211249
]

private def code19_39218 : List ℕ := [
  1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 5, 23, 3, 101, 21, 101, 101,
  15, 27, 101, 5, 17, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 21, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 5, 23, 3, 101, 101, 21, 101,
  1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 5, 23, 3, 101, 101, 101, 101,
  15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 57, 101, 101, 101,
  15, 27, 101, 5, 23, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 101,
  15, 27, 101, 5, 23, 3, 101, 21, 54, 1, 11, 0, 9, 101, 101, 1, 11, 0, 9, 101,
  101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 101, 101, 101, 15, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 23, 3, 101, 101, 101, 1, 11, 0, 9,
  101, 101, 101, 101, 101, 101, 15, 101, 101, 5
]

private def rows19_39218 : List (ℕ×ℕ) := (lift188 510510 19 base19_39218).zip code19_39218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_39218 : rows19_39218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_39218 : rows19_39218.map Prod.fst=lift188 510510 19 base19_39218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_39218 : (keep188 rows19_39218).length=94 := by decide

private def base19_40218 : List ℕ := [
  241279, 301339, 331369, 391429, 421459, 481519, 5659, 95749, 125779, 155809
]

private def code19_40218 : List ℕ := [
  101, 101, 101, 101, 101, 101, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 9, 9,
  27, 101, 45, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 101, 45, 101, 5,
  23, 3, 101, 45, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 11, 0, 9, 101,
  101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 1, 11, 0, 9, 101,
  101, 101, 101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 101, 101, 101, 101, 15, 101,
  33, 101, 5, 17, 3, 32, 101, 101, 1, 11, 0, 15, 101, 5, 23, 3, 101, 101, 101, 1,
  11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 33, 101, 15, 101, 101, 101, 101, 101, 15, 101,
  33, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 5, 23, 3, 101, 101, 101, 1, 11,
  0, 15, 36, 101, 101, 101, 101, 15, 101, 33
]

private def rows19_40218 : List (ℕ×ℕ) := (lift188 510510 19 base19_40218).zip code19_40218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_40218 : rows19_40218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_40218 : rows19_40218.map Prod.fst=lift188 510510 19 base19_40218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_40218 : (keep188 rows19_40218).length=100 := by decide

private def base19_41218 : List ℕ := [
  245899, 305959, 456109, 486139, 10279, 70339, 100369, 220489, 250519, 280549
]

private def code19_41218 : List ℕ := [
  11, 0, 15, 101, 101, 101, 101, 32, 15, 101, 33, 101, 5, 23, 3, 101, 101, 101, 1, 1,
  11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 33, 101, 5, 23, 3, 101, 101, 101, 101, 29,
  15, 38, 33, 101, 5, 23, 3, 41, 101, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 101,
  1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 33, 101, 5, 23, 3, 0, 101, 33, 101,
  101, 101, 101, 101, 33, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 11, 0, 101, 33, 101,
  101, 101, 101, 101, 33, 101, 101, 5, 23, 3, 101, 101, 101, 1, 15, 101, 101, 5, 23, 3,
  101, 27, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 101, 101, 33, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1, 11, 0, 101, 33, 101,
  101, 101, 101, 101, 33, 101, 101, 5, 23, 3, 101, 101, 101, 101, 33, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 33, 101, 101
]

private def rows19_41218 : List (ℕ×ℕ) := (lift188 510510 19 base19_41218).zip code19_41218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_41218 : rows19_41218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_41218 : rows19_41218.map Prod.fst=lift188 510510 19 base19_41218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_41218 : (keep188 rows19_41218).length=100 := by decide

private def base19_42218 : List ℕ := [
  340609, 370639, 430699, 460729, 102679, 132709, 162739, 222799, 252829, 312889
]

private def code19_42218 : List ℕ := [
  101, 101, 101, 101, 33, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 3,
  101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 33, 101, 101, 5, 23, 23, 3,
  101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 33, 101, 101, 5, 27, 101, 101,
  101, 101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 1, 11, 0,
  101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 9, 15, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1, 11, 0, 101,
  33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 27, 101, 1, 11, 0, 101,
  33, 101, 101, 48, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 9, 15, 48, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 33
]

private def rows19_42218 : List (ℕ×ℕ) := (lift188 510510 19 base19_42218).zip code19_42218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_42218 : rows19_42218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_42218 : rows19_42218.map Prod.fst=lift188 510510 19 base19_42218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_42218 : (keep188 rows19_42218).length=100 := by decide

private def base19_43218 : List ℕ := [
  402979, 463039, 493069, 14899, 44929, 104989, 135019, 165049, 195079, 225109
]

private def code19_43218 : List ℕ := [
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 0, 101,
  33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 101, 1, 11,
  0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 101, 101, 101,
  101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 33, 101,
  101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 15, 101, 33, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 15, 101, 101, 3, 101, 101, 101, 1, 11, 0, 101,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 101, 101, 101, 101, 101, 15, 101, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 9, 101
]

private def rows19_43218 : List (ℕ×ℕ) := (lift188 510510 19 base19_43218).zip code19_43218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_43218 : rows19_43218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_43218 : rows19_43218.map Prod.fst=lift188 510510 19 base19_43218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_43218 : (keep188 rows19_43218).length=114 := by decide

private def base19_44218 : List ℕ := [
  285169, 345229, 375259, 495379, 17209, 47239, 77269, 107299, 167359, 227419
]

private def code19_44218 : List ℕ := [
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 32, 41, 101,
  33, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 33, 101, 101, 101, 101, 21, 101, 1, 11,
  0, 15, 101, 101, 36, 101, 101, 15, 101, 33, 101, 5, 23, 3, 101, 101, 101, 101, 36, 33,
  101, 5, 23, 3, 101, 36, 101, 1, 11, 0, 33, 101, 101, 3, 101, 21, 101, 1, 11, 0,
  9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 5, 23, 23, 3, 101, 101, 101, 1, 11, 0,
  33, 101, 101, 101, 101, 101, 101, 101, 33, 101, 5, 5, 23, 3, 101, 101, 101, 1, 11, 0,
  33, 101, 101, 101, 101, 101, 101, 101, 33, 101
]

private def rows19_44218 : List (ℕ×ℕ) := (lift188 510510 19 base19_44218).zip code19_44218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_44218 : rows19_44218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_44218 : rows19_44218.map Prod.fst=lift188 510510 19 base19_44218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_44218 : (keep188 rows19_44218).length=106 := by decide

private def base19_45218 : List ℕ := [
  377569, 407599, 437629, 24139, 54169, 84199, 144259, 174289, 204319, 234349
]

private def code19_45218 : List ℕ := [
  11, 0, 33, 101, 101, 101, 101, 101, 101, 35, 33, 101, 5, 23, 3, 101, 101, 101, 1, 101,
  33, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 33, 101, 101, 101, 101, 101, 101, 1, 11,
  0, 32, 101, 101, 101, 101, 101, 101, 101, 33, 101, 5, 17, 3, 101, 101, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 0, 101, 101, 101,
  101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 29, 101, 101, 101, 101, 101, 101, 101, 33, 101, 101, 5, 23, 3,
  101, 101, 101, 1, 11, 0, 101, 33, 101, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101,
  101, 29, 101, 38, 101, 101, 5, 23, 3, 41, 101, 101, 15, 101, 33, 101, 5, 23, 3, 101,
  101, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 101, 5, 23, 3, 101, 101
]

private def rows19_45218 : List (ℕ×ℕ) := (lift188 510510 19 base19_45218).zip code19_45218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_45218 : rows19_45218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_45218 : rows19_45218.map Prod.fst=lift188 510510 19 base19_45218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_45218 : (keep188 rows19_45218).length=114 := by decide

private def base19_46218 : List ℕ := [
  264379, 324439, 384499, 414529, 28759, 88819, 148879, 178909, 299029, 329059
]

private def code19_46218 : List ℕ := [
  101, 101, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101,
  101, 101, 35, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 41, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 3, 101, 101,
  53, 1, 11, 0, 101, 33, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 101, 15, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101, 101, 101, 35, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 1, 11, 0, 101,
  33, 101, 101, 101, 101, 9, 15, 27, 101, 5, 23, 3, 23, 3, 35, 101, 101, 1, 11, 0,
  38, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 101, 101, 101, 101, 101, 101, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 101
]

private def rows19_46218 : List (ℕ×ℕ) := (lift188 510510 19 base19_46218).zip code19_46218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_46218 : rows19_46218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_46218 : rows19_46218.map Prod.fst=lift188 510510 19 base19_46218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_46218 : (keep188 rows19_46218).length=112 := by decide

private def base19_47218 : List ℕ := [
  359089, 419149, 449179, 479209, 509239, 31489, 91549, 181639, 241699, 271729
]

private def code19_47218 : List ℕ := [
  5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101,
  5, 23, 3, 101, 101, 101, 1, 11, 0, 27, 27, 101, 101, 101, 101, 101, 30, 101, 0, 101,
  101, 101, 101, 101, 101, 38, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 30, 101, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 15, 21, 101, 101, 101, 101, 15, 101, 11, 0, 101, 36,
  101, 101, 101, 101, 101, 101, 101, 101, 5, 23, 3, 101, 101, 101, 1, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 32, 9, 15, 27, 101, 5, 23, 23, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 101, 101, 101, 101, 101, 101, 9,
  15, 27, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 0, 101, 101, 101, 101, 101, 101, 9,
  15, 27, 101, 5, 23, 3, 101, 101, 101, 1, 11, 27, 101, 5, 23, 3, 101, 101, 101, 1,
  11, 0, 44, 101, 47, 101, 101, 44, 9, 15
]

private def rows19_47218 : List (ℕ×ℕ) := (lift188 510510 19 base19_47218).zip code19_47218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_47218 : rows19_47218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_47218 : rows19_47218.map Prod.fst=lift188 510510 19 base19_47218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_47218 : (keep188 rows19_47218).length=102 := by decide

private def base19_48218 : List ℕ := [
  421879, 451909, 13009, 103099, 163159, 193189, 313309, 343339, 373369, 433429
]

private def code19_48218 : List ℕ := [
  101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 27, 101, 5, 23, 3, 101, 101, 101,
  9, 15, 27, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 22, 101, 65, 101, 101, 9,
  15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 27, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 3, 101, 27, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 101, 101, 101, 101, 9,
  15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 0, 101, 101, 41, 101, 101, 101, 101, 101,
  9, 15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 0, 101, 5, 23, 3, 101, 27, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 0, 32, 101, 101, 65, 101, 101, 9,
  15, 101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 11, 0, 101, 101, 101, 101, 101, 101, 9,
  15, 101, 101, 5, 23, 3, 101, 27, 101, 1
]

private def rows19_48218 : List (ℕ×ℕ) := (lift188 510510 19 base19_48218).zip code19_48218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_48218 : rows19_48218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_48218 : rows19_48218.map Prod.fst=lift188 510510 19 base19_48218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_48218 : (keep188 rows19_48218).length=94 := by decide

private def base19_49218 : List ℕ := [
  463459, 45349, 75379, 195499, 225529, 255559, 315619, 345649, 405709, 495799
]

private def code19_49218 : List ℕ := [
  15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 32, 9, 101,
  101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 5, 23, 3,
  101, 101, 101, 1, 11, 0, 41, 101, 101, 101, 101, 101, 9, 15, 101, 101, 101, 101, 101, 101,
  101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 32, 101, 101, 65, 101, 101, 9, 15, 101, 101, 101, 5, 23, 3, 101,
  27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 11, 0, 101, 101, 101, 101, 101,
  32, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 1, 11, 0, 101, 101, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101
]

private def rows19_49218 : List (ℕ×ℕ) := (lift188 510510 19 base19_49218).zip code19_49218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_49218 : rows19_49218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_49218 : rows19_49218.map Prod.fst=lift188 510510 19 base19_49218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_49218 : (keep188 rows19_49218).length=103 := by decide

private def base19_50218 : List ℕ := [
  77689, 107719, 137749, 197809, 227839, 287899, 377989, 438049, 468079, 19939
]

private def code19_50218 : List ℕ := [
  101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 0, 41, 5,
  23, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 32, 101,
  101, 65, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 32, 9, 15, 15, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 9, 15, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 5, 17, 3, 101, 22, 33, 1, 11, 0,
  32, 101, 101, 65, 101, 101, 9, 15, 101, 101
]

private def rows19_50218 : List (ℕ×ℕ) := (lift188 510510 19 base19_50218).zip code19_50218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_50218 : rows19_50218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_50218 : rows19_50218.map Prod.fst=lift188 510510 19 base19_50218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_50218 : (keep188 rows19_50218).length=101 := by decide

private def base19_51218 : List ℕ := [
  79999, 110029, 170089, 260179, 320239, 350269, 470389, 500419, 116959, 146989
]

private def code19_51218 : List ℕ := [
  101, 5, 23, 3, 101, 24, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 0,
  101, 101, 101, 101, 101, 32, 9, 15, 101, 101, 5, 23, 3, 101, 101, 33, 1, 11, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 33, 1, 9, 15, 101,
  101, 5, 23, 3, 101, 101, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 9, 15, 101,
  101, 5, 23, 3, 101, 101, 33, 1, 11, 0, 101, 101, 101, 101, 101, 101, 33, 1, 11, 0,
  101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 3, 101, 101, 33, 1, 11,
  0, 41, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 101, 101, 101, 101, 9, 15, 101,
  101, 5, 23, 3, 101, 101, 33, 1, 11, 0, 101, 101, 101, 101, 9, 15, 101, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 41, 101, 101, 101, 101, 101, 101, 1, 11, 0, 41, 101, 101,
  101, 101, 101, 9, 15, 101, 101, 5, 23, 3
]

private def rows19_51218 : List (ℕ×ℕ) := (lift188 510510 19 base19_51218).zip code19_51218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_51218 : rows19_51218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_51218 : rows19_51218.map Prod.fst=lift188 510510 19 base19_51218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_51218 : (keep188 rows19_51218).length=97 := by decide

private def base19_52218 : List ℕ := [
  177019, 237079, 327169, 417259, 477319, 507349, 2089, 62149, 92179, 122209
]

private def code19_52218 : List ℕ := [
  65, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 29, 101, 101, 101,
  101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 27, 101, 1, 11, 0, 41, 101, 5, 23,
  3, 101, 101, 101, 1, 11, 0, 41, 57, 101, 101, 101, 101, 9, 15, 101, 101, 0, 41, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 101, 101, 1, 11, 11, 0, 41, 101,
  101, 57, 101, 101, 9, 15, 101, 101, 5, 23, 3, 101, 57, 101, 1, 15, 101, 101, 5, 23,
  3, 101, 101, 53, 1, 11, 0, 41, 101, 101, 101, 101, 101, 9, 101, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 0, 101, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 53, 101, 5, 17, 3, 32, 101, 101,
  1, 11, 0, 101, 101, 101, 101, 101, 101, 29, 63, 11, 0, 15, 63, 101, 101, 63, 101, 15,
  101, 101, 101, 5, 17, 3, 101, 101, 33, 1
]

private def rows19_52218 : List (ℕ×ℕ) := (lift188 510510 19 base19_52218).zip code19_52218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_52218 : rows19_52218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_52218 : rows19_52218.map Prod.fst=lift188 510510 19 base19_52218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_52218 : (keep188 rows19_52218).length=97 := by decide

private def base19_53218 : List ℕ := [
  152239, 182269, 242329, 302389, 332419, 452539, 482569, 34429, 124519, 184579
]

private def code19_53218 : List ℕ := [
  101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 1,
  11, 0, 9, 27, 101, 101, 101, 101, 101, 15, 101, 101, 5, 17, 3, 101, 101, 101, 101, 1,
  11, 0, 32, 63, 101, 101, 63, 101, 101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15,
  101, 101, 5, 17, 3, 101, 27, 101, 1, 11, 0, 53, 101, 101, 101, 50, 101, 101, 101, 101,
  101, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 29, 101, 17, 3, 101, 101, 101, 1,
  11, 0, 101, 101, 101, 101, 101, 101, 50, 101, 101, 101, 5, 11, 0, 101, 101, 101, 101, 101,
  101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 9, 15, 101, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101
]

private def rows19_53218 : List (ℕ×ℕ) := (lift188 510510 19 base19_53218).zip code19_53218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_53218 : rows19_53218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_53218 : rows19_53218.map Prod.fst=lift188 510510 19 base19_53218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_53218 : (keep188 rows19_53218).length=109 := by decide

private def base19_54218 : List ℕ := [
  214609, 334729, 364759, 394789, 454849, 484879, 6709, 66769, 96799, 246949
]

private def code19_54218 : List ℕ := [
  101, 101, 1, 11, 0, 53, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 3,
  101, 101, 101, 1, 11, 0, 29, 101, 50, 101, 101, 101, 9, 15, 53, 101, 5, 17, 101, 101,
  101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 17, 3, 101,
  101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 5, 5, 17, 3, 101,
  27, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 9, 15, 101, 101, 101, 101, 101, 101, 101,
  101, 9, 15, 53, 101, 5, 17, 3, 32, 101, 101, 1, 11, 0, 1, 11, 0, 32, 101, 101,
  101, 101, 101, 50, 101, 101, 101, 5, 17, 3, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 50, 101, 101, 101, 5, 17, 3, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 53, 101, 101, 101, 101, 3, 101, 101, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 50, 101, 101, 101, 5, 17
]

private def rows19_54218 : List (ℕ×ℕ) := (lift188 510510 19 base19_54218).zip code19_54218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_54218 : rows19_54218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_54218 : rows19_54218.map Prod.fst=lift188 510510 19 base19_54218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_54218 : (keep188 rows19_54218).length=104 := by decide

private def base19_55218 : List ℕ := [
  276979, 337039, 367069, 397099, 427129, 457159, 99109, 129139, 159169, 219229
]

private def code19_55218 : List ℕ := [
  101, 101, 101, 101, 50, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 101, 50, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17,
  3, 32, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 29, 101, 53, 101, 15, 101, 101,
  101, 101, 101, 15, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 50, 101, 101, 0, 9, 101, 101, 101,
  101, 101, 50, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101, 101, 1, 11, 0,
  29, 101, 50, 101, 101, 101, 101, 35, 53, 101, 5, 17, 3, 101, 101, 101, 50, 101, 101, 101,
  5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 101, 101, 3, 101, 101, 101, 1, 11, 0, 32,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17, 17, 3, 101, 27, 33, 1, 11, 0, 32,
  101, 101, 101, 101, 101, 27, 62, 101, 101, 5
]

private def rows19_55218 : List (ℕ×ℕ) := (lift188 510510 19 base19_55218).zip code19_55218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_55218 : rows19_55218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_55218 : rows19_55218.map Prod.fst=lift188 510510 19 base19_55218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_55218 : (keep188 rows19_55218).length=107 := by decide

private def base19_56218 : List ℕ := [
  279289, 309319, 339349, 399409, 459469, 489499, 45979, 106039, 256189, 316249
]

private def code19_56218 : List ℕ := [
  5, 17, 3, 101, 21, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 101, 101, 32,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5,
  17, 3, 101, 21, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 27, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 32, 101, 101, 101, 101, 101, 101, 1, 11, 0, 32, 101,
  101, 101, 101, 101, 9, 15, 101, 101, 5, 17, 3, 101, 22, 33, 29, 101, 50, 65, 101, 101,
  101, 35, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 0, 29, 101, 50, 101, 101, 101,
  101, 101, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101, 53, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 29, 101, 50, 101, 101, 101, 101, 101, 101, 53, 101, 5, 17, 3, 101,
  101, 101, 1, 11, 0, 29, 101, 50, 101, 101
]

private def rows19_56218 : List (ℕ×ℕ) := (lift188 510510 19 base19_56218).zip code19_56218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_56218 : rows19_56218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_56218 : rows19_56218.map Prod.fst=lift188 510510 19 base19_56218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_56218 : (keep188 rows19_56218).length=101 := by decide

private def base19_57218 : List ℕ := [
  376309, 436369, 466399, 496429, 20569, 50599, 80629, 140689, 170719, 200749
]

private def code19_57218 : List ℕ := [
  101, 101, 101, 101, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 29, 101, 50, 101, 101,
  101, 101, 15, 101, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 15, 101, 50, 3, 101,
  101, 101, 1, 11, 0, 29, 101, 50, 101, 101, 101, 101, 101, 53, 101, 5, 17, 50, 101, 101,
  101, 101, 15, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 53, 101, 5,
  17, 3, 35, 101, 101, 1, 11, 0, 29, 101, 50, 101, 101, 101, 101, 1, 11, 0, 101, 101,
  101, 101, 101, 101, 50, 101, 47, 101, 5, 17, 3, 101, 101, 101, 101, 101, 101, 101, 5, 17,
  3, 101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17,
  3, 62, 101, 101, 1, 11, 0, 27, 27, 101, 101, 101, 101, 101, 1, 11, 0, 101, 101, 101,
  101, 101, 101, 29, 101, 53, 101, 5, 17, 3, 32, 101, 101, 15, 101, 101, 101, 5, 17, 3,
  101, 101, 101, 1, 11, 0, 15, 21, 101, 101
]

private def rows19_57218 : List (ℕ×ℕ) := (lift188 510510 19 base19_57218).zip code19_57218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_57218 : rows19_57218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_57218 : rows19_57218.map Prod.fst=lift188 510510 19 base19_57218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_57218 : (keep188 rows19_57218).length=101 := by decide

private def base19_58218 : List ℕ := [
  230779, 260809, 320869, 380929, 410959, 22879, 52909, 112969, 142999, 203059
]

private def code19_58218 : List ℕ := [
  101, 101, 101, 1, 11, 0, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 5, 17, 3, 101,
  101, 101, 101, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 9, 21, 101, 101, 101,
  101, 101, 35, 101, 44, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 32, 101, 101, 101, 101,
  101, 101, 101, 101, 101, 101, 5, 17, 3, 101, 101, 101, 1, 11, 0, 101, 5, 17, 3, 44,
  101, 101, 1, 11, 0, 53, 22, 47, 101, 101, 101, 9, 15, 27, 101, 101, 1, 11, 0, 9,
  27, 101, 101, 101, 101, 101, 15, 101, 101, 5, 17, 3, 101, 101, 101, 29, 15, 53, 101, 5,
  17, 3, 32, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 101, 15, 101, 101, 5,
  17, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 1, 11, 0, 9, 101,
  101, 101, 101, 101, 101, 15, 101, 101, 5, 17, 3, 3, 101, 101, 101, 1, 11, 0, 9, 101,
  101, 101, 101, 101, 101, 15, 101, 101, 5, 17
]

private def rows19_58218 : List (ℕ×ℕ) := (lift188 510510 19 base19_58218).zip code19_58218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_58218 : rows19_58218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_58218 : rows19_58218.map Prod.fst=lift188 510510 19 base19_58218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_58218 : (keep188 rows19_58218).length=103 := by decide

private def base19_59218 : List ℕ := [
  263119, 413269, 443299, 473329, 27499, 207679, 237709, 297769, 327799, 357829
]

private def code19_59218 : List ℕ := [
  17, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 101, 15, 101, 101, 5, 0,
  9, 101, 50, 101, 101, 101, 101, 15, 53, 101, 5, 17, 3, 101, 101, 101, 1, 11, 101, 101,
  5, 17, 3, 101, 101, 101, 1, 11, 0, 9, 101, 101, 101, 101, 101, 50, 15, 11, 0, 9,
  101, 101, 101, 101, 101, 101, 15, 101, 101, 5, 17, 3, 101, 101, 101, 1, 3, 32, 101, 101,
  1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 53, 101, 5, 17, 101, 5, 17, 3, 32,
  101, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 101, 53, 0, 15, 101, 101, 101, 101,
  101, 15, 101, 53, 101, 5, 17, 3, 32, 101, 101, 1, 11, 11, 0, 15, 101, 101, 101, 101,
  101, 15, 101, 53, 101, 5, 17, 3, 32, 101, 33, 1, 101, 53, 101, 5, 17, 3, 32, 101,
  101, 1, 11, 0, 15, 101, 101, 101, 101, 101, 15, 1, 11, 0, 15, 101, 101, 101, 101, 101,
  15, 101, 53, 101, 5, 17, 3, 32, 101, 101
]

private def rows19_59218 : List (ℕ×ℕ) := (lift188 510510 19 base19_59218).zip code19_59218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_59218 : rows19_59218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_59218 : rows19_59218.map Prod.fst=lift188 510510 19 base19_59218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_59218 : (keep188 rows19_59218).length=94 := by decide

private def base19_60218 : List ℕ := [
  387859
]

private def code19_60218 : List ℕ := [
  15, 101, 53, 101, 5, 17, 3, 32, 101, 101, 1, 11, 0, 15, 101, 101, 101, 101, 101
]

private def rows19_60218 : List (ℕ×ℕ) := (lift188 510510 19 base19_60218).zip code19_60218

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19_60218 : rows19_60218.all (row188 9699690)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover19_60218 : rows19_60218.map Prod.fst=lift188 510510 19 base19_60218 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count19_60218 : (keep188 rows19_60218).length=9 := by decide

private theorem check_append218 {A B : List (ℕ×ℕ)}
    (hA:A.all (row188 9699690)=true) (hB:B.all (row188 9699690)=true) :
    (A++B).all (row188 9699690)=true := by
  simp only [List.all_append,hA,hB,Bool.and_self]

private theorem cover_append218 {A B : List (ℕ×ℕ)} {U V : List ℕ}
    (hA:A.map Prod.fst=lift188 510510 19 U) (hB:B.map Prod.fst=lift188 510510 19 V) :
    (A++B).map Prod.fst=lift188 510510 19 (U++V) := by
  rw [List.map_append,lift_append218,hA,hB]

private theorem count_append218 {A B : List (ℕ×ℕ)} {a b : ℕ}
    (hA:(keep188 A).length=a) (hB:(keep188 B).length=b) :
    (keep188 (A++B)).length=a+b := by
  rw [keep_append218,List.length_append,hA,hB]


private def baseG_0218 : List ℕ := base19_0218 ++ (base19_1218 ++ (base19_2218 ++ (base19_3218 ++ (base19_4218))))

private def rowsG_0218 : List (ℕ×ℕ) := rows19_0218 ++ (rows19_1218 ++ (rows19_2218 ++ (rows19_3218 ++ (rows19_4218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_0218 : rowsG_0218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_0218) (B:=rows19_1218 ++ (rows19_2218 ++ (rows19_3218 ++ (rows19_4218)))) check19_0218 (check_append218 (A:=rows19_1218) (B:=rows19_2218 ++ (rows19_3218 ++ (rows19_4218))) check19_1218 (check_append218 (A:=rows19_2218) (B:=rows19_3218 ++ (rows19_4218)) check19_2218 (check_append218 (A:=rows19_3218) (B:=rows19_4218) check19_3218 (check19_4218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_0218 : rowsG_0218.map Prod.fst=lift188 510510 19 baseG_0218 :=
  cover_append218 (A:=rows19_0218) (B:=rows19_1218 ++ (rows19_2218 ++ (rows19_3218 ++ (rows19_4218)))) (U:=base19_0218) (V:=base19_1218 ++ (base19_2218 ++ (base19_3218 ++ (base19_4218)))) cover19_0218 (cover_append218 (A:=rows19_1218) (B:=rows19_2218 ++ (rows19_3218 ++ (rows19_4218))) (U:=base19_1218) (V:=base19_2218 ++ (base19_3218 ++ (base19_4218))) cover19_1218 (cover_append218 (A:=rows19_2218) (B:=rows19_3218 ++ (rows19_4218)) (U:=base19_2218) (V:=base19_3218 ++ (base19_4218)) cover19_2218 (cover_append218 (A:=rows19_3218) (B:=rows19_4218) (U:=base19_3218) (V:=base19_4218) cover19_3218 (cover19_4218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_0218 : (keep188 rowsG_0218).length=452 :=
  count_append218 (A:=rows19_0218) (B:=rows19_1218 ++ (rows19_2218 ++ (rows19_3218 ++ (rows19_4218)))) (a:=93) (b:=359) count19_0218 (count_append218 (A:=rows19_1218) (B:=rows19_2218 ++ (rows19_3218 ++ (rows19_4218))) (a:=88) (b:=271) count19_1218 (count_append218 (A:=rows19_2218) (B:=rows19_3218 ++ (rows19_4218)) (a:=98) (b:=173) count19_2218 (count_append218 (A:=rows19_3218) (B:=rows19_4218) (a:=95) (b:=78) count19_3218 (count19_4218))))

private def baseG_1218 : List ℕ := base19_5218 ++ (base19_6218 ++ (base19_7218 ++ (base19_8218 ++ (base19_9218))))

private def rowsG_1218 : List (ℕ×ℕ) := rows19_5218 ++ (rows19_6218 ++ (rows19_7218 ++ (rows19_8218 ++ (rows19_9218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_1218 : rowsG_1218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_5218) (B:=rows19_6218 ++ (rows19_7218 ++ (rows19_8218 ++ (rows19_9218)))) check19_5218 (check_append218 (A:=rows19_6218) (B:=rows19_7218 ++ (rows19_8218 ++ (rows19_9218))) check19_6218 (check_append218 (A:=rows19_7218) (B:=rows19_8218 ++ (rows19_9218)) check19_7218 (check_append218 (A:=rows19_8218) (B:=rows19_9218) check19_8218 (check19_9218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_1218 : rowsG_1218.map Prod.fst=lift188 510510 19 baseG_1218 :=
  cover_append218 (A:=rows19_5218) (B:=rows19_6218 ++ (rows19_7218 ++ (rows19_8218 ++ (rows19_9218)))) (U:=base19_5218) (V:=base19_6218 ++ (base19_7218 ++ (base19_8218 ++ (base19_9218)))) cover19_5218 (cover_append218 (A:=rows19_6218) (B:=rows19_7218 ++ (rows19_8218 ++ (rows19_9218))) (U:=base19_6218) (V:=base19_7218 ++ (base19_8218 ++ (base19_9218))) cover19_6218 (cover_append218 (A:=rows19_7218) (B:=rows19_8218 ++ (rows19_9218)) (U:=base19_7218) (V:=base19_8218 ++ (base19_9218)) cover19_7218 (cover_append218 (A:=rows19_8218) (B:=rows19_9218) (U:=base19_8218) (V:=base19_9218) cover19_8218 (cover19_9218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_1218 : (keep188 rowsG_1218).length=489 :=
  count_append218 (A:=rows19_5218) (B:=rows19_6218 ++ (rows19_7218 ++ (rows19_8218 ++ (rows19_9218)))) (a:=89) (b:=400) count19_5218 (count_append218 (A:=rows19_6218) (B:=rows19_7218 ++ (rows19_8218 ++ (rows19_9218))) (a:=99) (b:=301) count19_6218 (count_append218 (A:=rows19_7218) (B:=rows19_8218 ++ (rows19_9218)) (a:=98) (b:=203) count19_7218 (count_append218 (A:=rows19_8218) (B:=rows19_9218) (a:=97) (b:=106) count19_8218 (count19_9218))))

private def baseG_2218 : List ℕ := base19_10218 ++ (base19_11218 ++ (base19_12218 ++ (base19_13218 ++ (base19_14218))))

private def rowsG_2218 : List (ℕ×ℕ) := rows19_10218 ++ (rows19_11218 ++ (rows19_12218 ++ (rows19_13218 ++ (rows19_14218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_2218 : rowsG_2218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_10218) (B:=rows19_11218 ++ (rows19_12218 ++ (rows19_13218 ++ (rows19_14218)))) check19_10218 (check_append218 (A:=rows19_11218) (B:=rows19_12218 ++ (rows19_13218 ++ (rows19_14218))) check19_11218 (check_append218 (A:=rows19_12218) (B:=rows19_13218 ++ (rows19_14218)) check19_12218 (check_append218 (A:=rows19_13218) (B:=rows19_14218) check19_13218 (check19_14218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_2218 : rowsG_2218.map Prod.fst=lift188 510510 19 baseG_2218 :=
  cover_append218 (A:=rows19_10218) (B:=rows19_11218 ++ (rows19_12218 ++ (rows19_13218 ++ (rows19_14218)))) (U:=base19_10218) (V:=base19_11218 ++ (base19_12218 ++ (base19_13218 ++ (base19_14218)))) cover19_10218 (cover_append218 (A:=rows19_11218) (B:=rows19_12218 ++ (rows19_13218 ++ (rows19_14218))) (U:=base19_11218) (V:=base19_12218 ++ (base19_13218 ++ (base19_14218))) cover19_11218 (cover_append218 (A:=rows19_12218) (B:=rows19_13218 ++ (rows19_14218)) (U:=base19_12218) (V:=base19_13218 ++ (base19_14218)) cover19_12218 (cover_append218 (A:=rows19_13218) (B:=rows19_14218) (U:=base19_13218) (V:=base19_14218) cover19_13218 (cover19_14218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_2218 : (keep188 rowsG_2218).length=481 :=
  count_append218 (A:=rows19_10218) (B:=rows19_11218 ++ (rows19_12218 ++ (rows19_13218 ++ (rows19_14218)))) (a:=99) (b:=382) count19_10218 (count_append218 (A:=rows19_11218) (B:=rows19_12218 ++ (rows19_13218 ++ (rows19_14218))) (a:=101) (b:=281) count19_11218 (count_append218 (A:=rows19_12218) (B:=rows19_13218 ++ (rows19_14218)) (a:=97) (b:=184) count19_12218 (count_append218 (A:=rows19_13218) (B:=rows19_14218) (a:=94) (b:=90) count19_13218 (count19_14218))))

private def baseG_3218 : List ℕ := base19_15218 ++ (base19_16218 ++ (base19_17218 ++ (base19_18218 ++ (base19_19218))))

private def rowsG_3218 : List (ℕ×ℕ) := rows19_15218 ++ (rows19_16218 ++ (rows19_17218 ++ (rows19_18218 ++ (rows19_19218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_3218 : rowsG_3218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_15218) (B:=rows19_16218 ++ (rows19_17218 ++ (rows19_18218 ++ (rows19_19218)))) check19_15218 (check_append218 (A:=rows19_16218) (B:=rows19_17218 ++ (rows19_18218 ++ (rows19_19218))) check19_16218 (check_append218 (A:=rows19_17218) (B:=rows19_18218 ++ (rows19_19218)) check19_17218 (check_append218 (A:=rows19_18218) (B:=rows19_19218) check19_18218 (check19_19218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_3218 : rowsG_3218.map Prod.fst=lift188 510510 19 baseG_3218 :=
  cover_append218 (A:=rows19_15218) (B:=rows19_16218 ++ (rows19_17218 ++ (rows19_18218 ++ (rows19_19218)))) (U:=base19_15218) (V:=base19_16218 ++ (base19_17218 ++ (base19_18218 ++ (base19_19218)))) cover19_15218 (cover_append218 (A:=rows19_16218) (B:=rows19_17218 ++ (rows19_18218 ++ (rows19_19218))) (U:=base19_16218) (V:=base19_17218 ++ (base19_18218 ++ (base19_19218))) cover19_16218 (cover_append218 (A:=rows19_17218) (B:=rows19_18218 ++ (rows19_19218)) (U:=base19_17218) (V:=base19_18218 ++ (base19_19218)) cover19_17218 (cover_append218 (A:=rows19_18218) (B:=rows19_19218) (U:=base19_18218) (V:=base19_19218) cover19_18218 (cover19_19218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_3218 : (keep188 rowsG_3218).length=465 :=
  count_append218 (A:=rows19_15218) (B:=rows19_16218 ++ (rows19_17218 ++ (rows19_18218 ++ (rows19_19218)))) (a:=87) (b:=378) count19_15218 (count_append218 (A:=rows19_16218) (B:=rows19_17218 ++ (rows19_18218 ++ (rows19_19218))) (a:=93) (b:=285) count19_16218 (count_append218 (A:=rows19_17218) (B:=rows19_18218 ++ (rows19_19218)) (a:=86) (b:=199) count19_17218 (count_append218 (A:=rows19_18218) (B:=rows19_19218) (a:=101) (b:=98) count19_18218 (count19_19218))))

private def baseG_4218 : List ℕ := base19_20218 ++ (base19_21218 ++ (base19_22218 ++ (base19_23218 ++ (base19_24218))))

private def rowsG_4218 : List (ℕ×ℕ) := rows19_20218 ++ (rows19_21218 ++ (rows19_22218 ++ (rows19_23218 ++ (rows19_24218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_4218 : rowsG_4218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_20218) (B:=rows19_21218 ++ (rows19_22218 ++ (rows19_23218 ++ (rows19_24218)))) check19_20218 (check_append218 (A:=rows19_21218) (B:=rows19_22218 ++ (rows19_23218 ++ (rows19_24218))) check19_21218 (check_append218 (A:=rows19_22218) (B:=rows19_23218 ++ (rows19_24218)) check19_22218 (check_append218 (A:=rows19_23218) (B:=rows19_24218) check19_23218 (check19_24218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_4218 : rowsG_4218.map Prod.fst=lift188 510510 19 baseG_4218 :=
  cover_append218 (A:=rows19_20218) (B:=rows19_21218 ++ (rows19_22218 ++ (rows19_23218 ++ (rows19_24218)))) (U:=base19_20218) (V:=base19_21218 ++ (base19_22218 ++ (base19_23218 ++ (base19_24218)))) cover19_20218 (cover_append218 (A:=rows19_21218) (B:=rows19_22218 ++ (rows19_23218 ++ (rows19_24218))) (U:=base19_21218) (V:=base19_22218 ++ (base19_23218 ++ (base19_24218))) cover19_21218 (cover_append218 (A:=rows19_22218) (B:=rows19_23218 ++ (rows19_24218)) (U:=base19_22218) (V:=base19_23218 ++ (base19_24218)) cover19_22218 (cover_append218 (A:=rows19_23218) (B:=rows19_24218) (U:=base19_23218) (V:=base19_24218) cover19_23218 (cover19_24218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_4218 : (keep188 rowsG_4218).length=471 :=
  count_append218 (A:=rows19_20218) (B:=rows19_21218 ++ (rows19_22218 ++ (rows19_23218 ++ (rows19_24218)))) (a:=85) (b:=386) count19_20218 (count_append218 (A:=rows19_21218) (B:=rows19_22218 ++ (rows19_23218 ++ (rows19_24218))) (a:=95) (b:=291) count19_21218 (count_append218 (A:=rows19_22218) (B:=rows19_23218 ++ (rows19_24218)) (a:=87) (b:=204) count19_22218 (count_append218 (A:=rows19_23218) (B:=rows19_24218) (a:=103) (b:=101) count19_23218 (count19_24218))))

private def baseG_5218 : List ℕ := base19_25218 ++ (base19_26218 ++ (base19_27218 ++ (base19_28218 ++ (base19_29218))))

private def rowsG_5218 : List (ℕ×ℕ) := rows19_25218 ++ (rows19_26218 ++ (rows19_27218 ++ (rows19_28218 ++ (rows19_29218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_5218 : rowsG_5218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_25218) (B:=rows19_26218 ++ (rows19_27218 ++ (rows19_28218 ++ (rows19_29218)))) check19_25218 (check_append218 (A:=rows19_26218) (B:=rows19_27218 ++ (rows19_28218 ++ (rows19_29218))) check19_26218 (check_append218 (A:=rows19_27218) (B:=rows19_28218 ++ (rows19_29218)) check19_27218 (check_append218 (A:=rows19_28218) (B:=rows19_29218) check19_28218 (check19_29218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_5218 : rowsG_5218.map Prod.fst=lift188 510510 19 baseG_5218 :=
  cover_append218 (A:=rows19_25218) (B:=rows19_26218 ++ (rows19_27218 ++ (rows19_28218 ++ (rows19_29218)))) (U:=base19_25218) (V:=base19_26218 ++ (base19_27218 ++ (base19_28218 ++ (base19_29218)))) cover19_25218 (cover_append218 (A:=rows19_26218) (B:=rows19_27218 ++ (rows19_28218 ++ (rows19_29218))) (U:=base19_26218) (V:=base19_27218 ++ (base19_28218 ++ (base19_29218))) cover19_26218 (cover_append218 (A:=rows19_27218) (B:=rows19_28218 ++ (rows19_29218)) (U:=base19_27218) (V:=base19_28218 ++ (base19_29218)) cover19_27218 (cover_append218 (A:=rows19_28218) (B:=rows19_29218) (U:=base19_28218) (V:=base19_29218) cover19_28218 (cover19_29218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_5218 : (keep188 rowsG_5218).length=459 :=
  count_append218 (A:=rows19_25218) (B:=rows19_26218 ++ (rows19_27218 ++ (rows19_28218 ++ (rows19_29218)))) (a:=93) (b:=366) count19_25218 (count_append218 (A:=rows19_26218) (B:=rows19_27218 ++ (rows19_28218 ++ (rows19_29218))) (a:=105) (b:=261) count19_26218 (count_append218 (A:=rows19_27218) (B:=rows19_28218 ++ (rows19_29218)) (a:=86) (b:=175) count19_27218 (count_append218 (A:=rows19_28218) (B:=rows19_29218) (a:=91) (b:=84) count19_28218 (count19_29218))))

private def baseG_6218 : List ℕ := base19_30218 ++ (base19_31218 ++ (base19_32218 ++ (base19_33218 ++ (base19_34218))))

private def rowsG_6218 : List (ℕ×ℕ) := rows19_30218 ++ (rows19_31218 ++ (rows19_32218 ++ (rows19_33218 ++ (rows19_34218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_6218 : rowsG_6218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_30218) (B:=rows19_31218 ++ (rows19_32218 ++ (rows19_33218 ++ (rows19_34218)))) check19_30218 (check_append218 (A:=rows19_31218) (B:=rows19_32218 ++ (rows19_33218 ++ (rows19_34218))) check19_31218 (check_append218 (A:=rows19_32218) (B:=rows19_33218 ++ (rows19_34218)) check19_32218 (check_append218 (A:=rows19_33218) (B:=rows19_34218) check19_33218 (check19_34218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_6218 : rowsG_6218.map Prod.fst=lift188 510510 19 baseG_6218 :=
  cover_append218 (A:=rows19_30218) (B:=rows19_31218 ++ (rows19_32218 ++ (rows19_33218 ++ (rows19_34218)))) (U:=base19_30218) (V:=base19_31218 ++ (base19_32218 ++ (base19_33218 ++ (base19_34218)))) cover19_30218 (cover_append218 (A:=rows19_31218) (B:=rows19_32218 ++ (rows19_33218 ++ (rows19_34218))) (U:=base19_31218) (V:=base19_32218 ++ (base19_33218 ++ (base19_34218))) cover19_31218 (cover_append218 (A:=rows19_32218) (B:=rows19_33218 ++ (rows19_34218)) (U:=base19_32218) (V:=base19_33218 ++ (base19_34218)) cover19_32218 (cover_append218 (A:=rows19_33218) (B:=rows19_34218) (U:=base19_33218) (V:=base19_34218) cover19_33218 (cover19_34218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_6218 : (keep188 rowsG_6218).length=439 :=
  count_append218 (A:=rows19_30218) (B:=rows19_31218 ++ (rows19_32218 ++ (rows19_33218 ++ (rows19_34218)))) (a:=82) (b:=357) count19_30218 (count_append218 (A:=rows19_31218) (B:=rows19_32218 ++ (rows19_33218 ++ (rows19_34218))) (a:=94) (b:=263) count19_31218 (count_append218 (A:=rows19_32218) (B:=rows19_33218 ++ (rows19_34218)) (a:=89) (b:=174) count19_32218 (count_append218 (A:=rows19_33218) (B:=rows19_34218) (a:=94) (b:=80) count19_33218 (count19_34218))))

private def baseG_7218 : List ℕ := base19_35218 ++ (base19_36218 ++ (base19_37218 ++ (base19_38218 ++ (base19_39218))))

private def rowsG_7218 : List (ℕ×ℕ) := rows19_35218 ++ (rows19_36218 ++ (rows19_37218 ++ (rows19_38218 ++ (rows19_39218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_7218 : rowsG_7218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_35218) (B:=rows19_36218 ++ (rows19_37218 ++ (rows19_38218 ++ (rows19_39218)))) check19_35218 (check_append218 (A:=rows19_36218) (B:=rows19_37218 ++ (rows19_38218 ++ (rows19_39218))) check19_36218 (check_append218 (A:=rows19_37218) (B:=rows19_38218 ++ (rows19_39218)) check19_37218 (check_append218 (A:=rows19_38218) (B:=rows19_39218) check19_38218 (check19_39218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_7218 : rowsG_7218.map Prod.fst=lift188 510510 19 baseG_7218 :=
  cover_append218 (A:=rows19_35218) (B:=rows19_36218 ++ (rows19_37218 ++ (rows19_38218 ++ (rows19_39218)))) (U:=base19_35218) (V:=base19_36218 ++ (base19_37218 ++ (base19_38218 ++ (base19_39218)))) cover19_35218 (cover_append218 (A:=rows19_36218) (B:=rows19_37218 ++ (rows19_38218 ++ (rows19_39218))) (U:=base19_36218) (V:=base19_37218 ++ (base19_38218 ++ (base19_39218))) cover19_36218 (cover_append218 (A:=rows19_37218) (B:=rows19_38218 ++ (rows19_39218)) (U:=base19_37218) (V:=base19_38218 ++ (base19_39218)) cover19_37218 (cover_append218 (A:=rows19_38218) (B:=rows19_39218) (U:=base19_38218) (V:=base19_39218) cover19_38218 (cover19_39218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_7218 : (keep188 rowsG_7218).length=517 :=
  count_append218 (A:=rows19_35218) (B:=rows19_36218 ++ (rows19_37218 ++ (rows19_38218 ++ (rows19_39218)))) (a:=112) (b:=405) count19_35218 (count_append218 (A:=rows19_36218) (B:=rows19_37218 ++ (rows19_38218 ++ (rows19_39218))) (a:=111) (b:=294) count19_36218 (count_append218 (A:=rows19_37218) (B:=rows19_38218 ++ (rows19_39218)) (a:=102) (b:=192) count19_37218 (count_append218 (A:=rows19_38218) (B:=rows19_39218) (a:=98) (b:=94) count19_38218 (count19_39218))))

private def baseG_8218 : List ℕ := base19_40218 ++ (base19_41218 ++ (base19_42218 ++ (base19_43218 ++ (base19_44218))))

private def rowsG_8218 : List (ℕ×ℕ) := rows19_40218 ++ (rows19_41218 ++ (rows19_42218 ++ (rows19_43218 ++ (rows19_44218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_8218 : rowsG_8218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_40218) (B:=rows19_41218 ++ (rows19_42218 ++ (rows19_43218 ++ (rows19_44218)))) check19_40218 (check_append218 (A:=rows19_41218) (B:=rows19_42218 ++ (rows19_43218 ++ (rows19_44218))) check19_41218 (check_append218 (A:=rows19_42218) (B:=rows19_43218 ++ (rows19_44218)) check19_42218 (check_append218 (A:=rows19_43218) (B:=rows19_44218) check19_43218 (check19_44218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_8218 : rowsG_8218.map Prod.fst=lift188 510510 19 baseG_8218 :=
  cover_append218 (A:=rows19_40218) (B:=rows19_41218 ++ (rows19_42218 ++ (rows19_43218 ++ (rows19_44218)))) (U:=base19_40218) (V:=base19_41218 ++ (base19_42218 ++ (base19_43218 ++ (base19_44218)))) cover19_40218 (cover_append218 (A:=rows19_41218) (B:=rows19_42218 ++ (rows19_43218 ++ (rows19_44218))) (U:=base19_41218) (V:=base19_42218 ++ (base19_43218 ++ (base19_44218))) cover19_41218 (cover_append218 (A:=rows19_42218) (B:=rows19_43218 ++ (rows19_44218)) (U:=base19_42218) (V:=base19_43218 ++ (base19_44218)) cover19_42218 (cover_append218 (A:=rows19_43218) (B:=rows19_44218) (U:=base19_43218) (V:=base19_44218) cover19_43218 (cover19_44218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_8218 : (keep188 rowsG_8218).length=520 :=
  count_append218 (A:=rows19_40218) (B:=rows19_41218 ++ (rows19_42218 ++ (rows19_43218 ++ (rows19_44218)))) (a:=100) (b:=420) count19_40218 (count_append218 (A:=rows19_41218) (B:=rows19_42218 ++ (rows19_43218 ++ (rows19_44218))) (a:=100) (b:=320) count19_41218 (count_append218 (A:=rows19_42218) (B:=rows19_43218 ++ (rows19_44218)) (a:=100) (b:=220) count19_42218 (count_append218 (A:=rows19_43218) (B:=rows19_44218) (a:=114) (b:=106) count19_43218 (count19_44218))))

private def baseG_9218 : List ℕ := base19_45218 ++ (base19_46218 ++ (base19_47218 ++ (base19_48218 ++ (base19_49218))))

private def rowsG_9218 : List (ℕ×ℕ) := rows19_45218 ++ (rows19_46218 ++ (rows19_47218 ++ (rows19_48218 ++ (rows19_49218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_9218 : rowsG_9218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_45218) (B:=rows19_46218 ++ (rows19_47218 ++ (rows19_48218 ++ (rows19_49218)))) check19_45218 (check_append218 (A:=rows19_46218) (B:=rows19_47218 ++ (rows19_48218 ++ (rows19_49218))) check19_46218 (check_append218 (A:=rows19_47218) (B:=rows19_48218 ++ (rows19_49218)) check19_47218 (check_append218 (A:=rows19_48218) (B:=rows19_49218) check19_48218 (check19_49218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_9218 : rowsG_9218.map Prod.fst=lift188 510510 19 baseG_9218 :=
  cover_append218 (A:=rows19_45218) (B:=rows19_46218 ++ (rows19_47218 ++ (rows19_48218 ++ (rows19_49218)))) (U:=base19_45218) (V:=base19_46218 ++ (base19_47218 ++ (base19_48218 ++ (base19_49218)))) cover19_45218 (cover_append218 (A:=rows19_46218) (B:=rows19_47218 ++ (rows19_48218 ++ (rows19_49218))) (U:=base19_46218) (V:=base19_47218 ++ (base19_48218 ++ (base19_49218))) cover19_46218 (cover_append218 (A:=rows19_47218) (B:=rows19_48218 ++ (rows19_49218)) (U:=base19_47218) (V:=base19_48218 ++ (base19_49218)) cover19_47218 (cover_append218 (A:=rows19_48218) (B:=rows19_49218) (U:=base19_48218) (V:=base19_49218) cover19_48218 (cover19_49218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_9218 : (keep188 rowsG_9218).length=525 :=
  count_append218 (A:=rows19_45218) (B:=rows19_46218 ++ (rows19_47218 ++ (rows19_48218 ++ (rows19_49218)))) (a:=114) (b:=411) count19_45218 (count_append218 (A:=rows19_46218) (B:=rows19_47218 ++ (rows19_48218 ++ (rows19_49218))) (a:=112) (b:=299) count19_46218 (count_append218 (A:=rows19_47218) (B:=rows19_48218 ++ (rows19_49218)) (a:=102) (b:=197) count19_47218 (count_append218 (A:=rows19_48218) (B:=rows19_49218) (a:=94) (b:=103) count19_48218 (count19_49218))))

private def baseG_10218 : List ℕ := base19_50218 ++ (base19_51218 ++ (base19_52218 ++ (base19_53218 ++ (base19_54218))))

private def rowsG_10218 : List (ℕ×ℕ) := rows19_50218 ++ (rows19_51218 ++ (rows19_52218 ++ (rows19_53218 ++ (rows19_54218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_10218 : rowsG_10218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_50218) (B:=rows19_51218 ++ (rows19_52218 ++ (rows19_53218 ++ (rows19_54218)))) check19_50218 (check_append218 (A:=rows19_51218) (B:=rows19_52218 ++ (rows19_53218 ++ (rows19_54218))) check19_51218 (check_append218 (A:=rows19_52218) (B:=rows19_53218 ++ (rows19_54218)) check19_52218 (check_append218 (A:=rows19_53218) (B:=rows19_54218) check19_53218 (check19_54218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_10218 : rowsG_10218.map Prod.fst=lift188 510510 19 baseG_10218 :=
  cover_append218 (A:=rows19_50218) (B:=rows19_51218 ++ (rows19_52218 ++ (rows19_53218 ++ (rows19_54218)))) (U:=base19_50218) (V:=base19_51218 ++ (base19_52218 ++ (base19_53218 ++ (base19_54218)))) cover19_50218 (cover_append218 (A:=rows19_51218) (B:=rows19_52218 ++ (rows19_53218 ++ (rows19_54218))) (U:=base19_51218) (V:=base19_52218 ++ (base19_53218 ++ (base19_54218))) cover19_51218 (cover_append218 (A:=rows19_52218) (B:=rows19_53218 ++ (rows19_54218)) (U:=base19_52218) (V:=base19_53218 ++ (base19_54218)) cover19_52218 (cover_append218 (A:=rows19_53218) (B:=rows19_54218) (U:=base19_53218) (V:=base19_54218) cover19_53218 (cover19_54218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_10218 : (keep188 rowsG_10218).length=508 :=
  count_append218 (A:=rows19_50218) (B:=rows19_51218 ++ (rows19_52218 ++ (rows19_53218 ++ (rows19_54218)))) (a:=101) (b:=407) count19_50218 (count_append218 (A:=rows19_51218) (B:=rows19_52218 ++ (rows19_53218 ++ (rows19_54218))) (a:=97) (b:=310) count19_51218 (count_append218 (A:=rows19_52218) (B:=rows19_53218 ++ (rows19_54218)) (a:=97) (b:=213) count19_52218 (count_append218 (A:=rows19_53218) (B:=rows19_54218) (a:=109) (b:=104) count19_53218 (count19_54218))))

private def baseG_11218 : List ℕ := base19_55218 ++ (base19_56218 ++ (base19_57218 ++ (base19_58218 ++ (base19_59218))))

private def rowsG_11218 : List (ℕ×ℕ) := rows19_55218 ++ (rows19_56218 ++ (rows19_57218 ++ (rows19_58218 ++ (rows19_59218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_11218 : rowsG_11218.all (row188 9699690)=true :=
  check_append218 (A:=rows19_55218) (B:=rows19_56218 ++ (rows19_57218 ++ (rows19_58218 ++ (rows19_59218)))) check19_55218 (check_append218 (A:=rows19_56218) (B:=rows19_57218 ++ (rows19_58218 ++ (rows19_59218))) check19_56218 (check_append218 (A:=rows19_57218) (B:=rows19_58218 ++ (rows19_59218)) check19_57218 (check_append218 (A:=rows19_58218) (B:=rows19_59218) check19_58218 (check19_59218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_11218 : rowsG_11218.map Prod.fst=lift188 510510 19 baseG_11218 :=
  cover_append218 (A:=rows19_55218) (B:=rows19_56218 ++ (rows19_57218 ++ (rows19_58218 ++ (rows19_59218)))) (U:=base19_55218) (V:=base19_56218 ++ (base19_57218 ++ (base19_58218 ++ (base19_59218)))) cover19_55218 (cover_append218 (A:=rows19_56218) (B:=rows19_57218 ++ (rows19_58218 ++ (rows19_59218))) (U:=base19_56218) (V:=base19_57218 ++ (base19_58218 ++ (base19_59218))) cover19_56218 (cover_append218 (A:=rows19_57218) (B:=rows19_58218 ++ (rows19_59218)) (U:=base19_57218) (V:=base19_58218 ++ (base19_59218)) cover19_57218 (cover_append218 (A:=rows19_58218) (B:=rows19_59218) (U:=base19_58218) (V:=base19_59218) cover19_58218 (cover19_59218))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_11218 : (keep188 rowsG_11218).length=506 :=
  count_append218 (A:=rows19_55218) (B:=rows19_56218 ++ (rows19_57218 ++ (rows19_58218 ++ (rows19_59218)))) (a:=107) (b:=399) count19_55218 (count_append218 (A:=rows19_56218) (B:=rows19_57218 ++ (rows19_58218 ++ (rows19_59218))) (a:=101) (b:=298) count19_56218 (count_append218 (A:=rows19_57218) (B:=rows19_58218 ++ (rows19_59218)) (a:=101) (b:=197) count19_57218 (count_append218 (A:=rows19_58218) (B:=rows19_59218) (a:=103) (b:=94) count19_58218 (count19_59218))))

private def baseG_12218 : List ℕ := base19_60218

private def rowsG_12218 : List (ℕ×ℕ) := rows19_60218

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkG_12218 : rowsG_12218.all (row188 9699690)=true :=
  check19_60218

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem coverG_12218 : rowsG_12218.map Prod.fst=lift188 510510 19 baseG_12218 :=
  cover19_60218

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem countG_12218 : (keep188 rowsG_12218).length=9 :=
  count19_60218

private def base19218 : List ℕ := baseG_0218 ++ (baseG_1218 ++ (baseG_2218 ++ (baseG_3218 ++ (baseG_4218 ++ (baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218))))))))))))

private def table19218 : List (ℕ×ℕ) := rowsG_0218 ++ (rowsG_1218 ++ (rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem base_eq218 : base19218=allow17188 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19218 : table19218.all (row188 9699690)=true :=
  check_append218 (A:=rowsG_0218) (B:=rowsG_1218 ++ (rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))))) checkG_0218 (check_append218 (A:=rowsG_1218) (B:=rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))))) checkG_1218 (check_append218 (A:=rowsG_2218) (B:=rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))) checkG_2218 (check_append218 (A:=rowsG_3218) (B:=rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))) checkG_3218 (check_append218 (A:=rowsG_4218) (B:=rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))) checkG_4218 (check_append218 (A:=rowsG_5218) (B:=rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))) checkG_5218 (check_append218 (A:=rowsG_6218) (B:=rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))) checkG_6218 (check_append218 (A:=rowsG_7218) (B:=rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))) checkG_7218 (check_append218 (A:=rowsG_8218) (B:=rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))) checkG_8218 (check_append218 (A:=rowsG_9218) (B:=rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))) checkG_9218 (check_append218 (A:=rowsG_10218) (B:=rowsG_11218 ++ (rowsG_12218)) checkG_10218 (check_append218 (A:=rowsG_11218) (B:=rowsG_12218) checkG_11218 (checkG_12218))))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover19218 : table19218.map Prod.fst=lift188 510510 19 allow17188 := by
  rw [←base_eq218]
  exact cover_append218 (A:=rowsG_0218) (B:=rowsG_1218 ++ (rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))))) (U:=baseG_0218) (V:=baseG_1218 ++ (baseG_2218 ++ (baseG_3218 ++ (baseG_4218 ++ (baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218)))))))))))) coverG_0218 (cover_append218 (A:=rowsG_1218) (B:=rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))))) (U:=baseG_1218) (V:=baseG_2218 ++ (baseG_3218 ++ (baseG_4218 ++ (baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218))))))))))) coverG_1218 (cover_append218 (A:=rowsG_2218) (B:=rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))) (U:=baseG_2218) (V:=baseG_3218 ++ (baseG_4218 ++ (baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218)))))))))) coverG_2218 (cover_append218 (A:=rowsG_3218) (B:=rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))) (U:=baseG_3218) (V:=baseG_4218 ++ (baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218))))))))) coverG_3218 (cover_append218 (A:=rowsG_4218) (B:=rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))) (U:=baseG_4218) (V:=baseG_5218 ++ (baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218)))))))) coverG_4218 (cover_append218 (A:=rowsG_5218) (B:=rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))) (U:=baseG_5218) (V:=baseG_6218 ++ (baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218))))))) coverG_5218 (cover_append218 (A:=rowsG_6218) (B:=rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))) (U:=baseG_6218) (V:=baseG_7218 ++ (baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218)))))) coverG_6218 (cover_append218 (A:=rowsG_7218) (B:=rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))) (U:=baseG_7218) (V:=baseG_8218 ++ (baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218))))) coverG_7218 (cover_append218 (A:=rowsG_8218) (B:=rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))) (U:=baseG_8218) (V:=baseG_9218 ++ (baseG_10218 ++ (baseG_11218 ++ (baseG_12218)))) coverG_8218 (cover_append218 (A:=rowsG_9218) (B:=rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))) (U:=baseG_9218) (V:=baseG_10218 ++ (baseG_11218 ++ (baseG_12218))) coverG_9218 (cover_append218 (A:=rowsG_10218) (B:=rowsG_11218 ++ (rowsG_12218)) (U:=baseG_10218) (V:=baseG_11218 ++ (baseG_12218)) coverG_10218 (cover_append218 (A:=rowsG_11218) (B:=rowsG_12218) (U:=baseG_11218) (V:=baseG_12218) coverG_11218 (coverG_12218))))))))))))

private def allow19218 : List ℕ := keep188 table19218

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem count19218 : allow19218.length=5841 :=
  count_append218 (A:=rowsG_0218) (B:=rowsG_1218 ++ (rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))))) (a:=452) (b:=5389) countG_0218 (count_append218 (A:=rowsG_1218) (B:=rowsG_2218 ++ (rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))))) (a:=489) (b:=4900) countG_1218 (count_append218 (A:=rowsG_2218) (B:=rowsG_3218 ++ (rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))))) (a:=481) (b:=4419) countG_2218 (count_append218 (A:=rowsG_3218) (B:=rowsG_4218 ++ (rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))))) (a:=465) (b:=3954) countG_3218 (count_append218 (A:=rowsG_4218) (B:=rowsG_5218 ++ (rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))))) (a:=471) (b:=3483) countG_4218 (count_append218 (A:=rowsG_5218) (B:=rowsG_6218 ++ (rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))))) (a:=459) (b:=3024) countG_5218 (count_append218 (A:=rowsG_6218) (B:=rowsG_7218 ++ (rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))))) (a:=439) (b:=2585) countG_6218 (count_append218 (A:=rowsG_7218) (B:=rowsG_8218 ++ (rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))))) (a:=517) (b:=2068) countG_7218 (count_append218 (A:=rowsG_8218) (B:=rowsG_9218 ++ (rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218)))) (a:=520) (b:=1548) countG_8218 (count_append218 (A:=rowsG_9218) (B:=rowsG_10218 ++ (rowsG_11218 ++ (rowsG_12218))) (a:=525) (b:=1023) countG_9218 (count_append218 (A:=rowsG_10218) (B:=rowsG_11218 ++ (rowsG_12218)) (a:=508) (b:=515) countG_10218 (count_append218 (A:=rowsG_11218) (B:=rowsG_12218) (a:=506) (b:=9) countG_11218 (countG_12218))))))))))))

/-- All 101 upper-half sums restrict the endpoint to the new
certificate list modulo the full primorial through 19. -/
theorem small_cover_sieve218 {p:ℕ}(hp:p.Prime)(hb:219 < p)(hs:SmallCover188 p):
    p%9699690∈allow19218:=by
  have E := small_cover_sieve188 hp hb hs
  exact sieve_step188 (M:=510510) (l:=19) hp hs hb (by decide) (by decide) (by decide) (by decide)
    E cover19218 check19218

theorem goldbach_sieve218 {p:ℕ}(hp:p.Prime)(hb:219 < p)(hg:goldbachUpTo p):
    p%9699690∈allow19218:=small_cover_sieve218 hp hb (cover_from_goldbach188 hp hb hg)

theorem finite_gap_outside218 {p:ℕ}(hp:p.Prime)(hb:219 < p)(h:p%9699690∉allow19218):
    ∃ t≤100,∀ a≤t,¬((p-2*a).Prime∧(p-2*(t-a)).Prime):=by
  by_contra hn
  have H:SmallCover188 p:=by
    intro t ht
    by_contra! E
    exact hn ⟨t,ht,fun a ha J=>E a ha J.1 J.2⟩
  exact h (small_cover_sieve218 hp hb H)

private theorem endpoint_count_generic218 (R:List ℕ)(hc:R.length=5841)
    (hs:∀ p:ℕ,p.Prime → 219 < p → goldbachUpTo p → p % 9699690 ∈ R) (N:ℕ):
    endpointCount188 N≤220+5841*(N/9699690+1):=by
  classical
  let S:Finset ℕ:=(Finset.range (N+1)).filter (fun p=> p.Prime∧goldbachUpTo p)
  let B:=S.filter (fun p=>219<p)
  let A:=S.filter (fun p=>¬219<p)
  let T:=R.toFinset ×ˢ Finset.range (N/9699690+1)
  have hA:A.card≤220:=by
    calc
      A.card≤(Finset.range 220).card:=by
        apply Finset.card_le_card
        intro p hp
        have h:= (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      _=220:=Finset.card_range _
  let f:=fun p:ℕ=>(p%9699690,p/9699690)
  have hMap:∀ p∈B,f p∈T:=by
    intro p hp
    obtain ⟨hP,hBig⟩:=Finset.mem_filter.mp hp
    obtain ⟨hRange,hPrime,hGold⟩:=Finset.mem_filter.mp hP
    have H:=hs p hPrime hBig hGold
    have hN:p≤N:=by have J:=Finset.mem_range.mp hRange;omega
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr H,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hN))⟩
  have hInj:Set.InjOn f (↑B):=by
    intro p hp q hq h
    have E:=congrArg Prod.fst h
    have F:=congrArg Prod.snd h
    dsimp[f] at E F
    have P:=Nat.mod_add_div p 9699690
    rw[E,F,Nat.mod_add_div] at P
    exact P.symm
  have hB:B.card≤T.card:=Finset.card_le_card_of_injOn f hMap hInj
  have hT:T.card≤5841*(N/9699690+1):=by
    dsimp[T]
    rw[Finset.card_product,Finset.card_range]
    have H:=List.toFinset_card_le R
    rw[hc] at H
    exact Nat.mul_le_mul_right _ H
  have hPart:=Finset.card_filter_add_card_filter_not (s:=S) (fun p=>219<p)
  change B.card+A.card=S.card at hPart
  change S.card≤220+5841*(N/9699690+1)
  omega

/-- The concrete certified list gives the explicit bound for all N. -/
theorem endpoint_count_bound218 (N:ℕ):
    endpointCount188 N≤220+5841*(N/9699690+1):=
  endpoint_count_generic218 allow19218 count19218
    (fun p hp hb hg=>goldbach_sieve218 hp hb hg) N


/-- For each small deficit, use only one ordering of the candidate pair. -/
private def unordered224 (M r t : ℕ) : Finset ℕ :=
  (Finset.range (t+1)).filter (fun a => a≤t-a ∧ pair188 M r t a=true)

/-- Collect both offsets from every uniquely admissible unordered split. -/
private def forced224 (M r : ℕ) : Finset ℕ :=
  (Finset.range 101).biUnion fun t =>
    if (unordered224 M r t).card=1 then
      (unordered224 M r t).biUnion fun a => {2*a,2*(t-a)}
    else ∅

private theorem forced_bound224 {M r d : ℕ} (h : d∈forced224 M r) : d≤200 := by
  obtain ⟨t,ht,hd⟩:=Finset.mem_biUnion.mp h
  have ht' := Finset.mem_range.mp ht
  split_ifs at hd with hc
  · obtain ⟨a,ha,hd'⟩:=Finset.mem_biUnion.mp hd
    have H:=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd'
    rcases hd' with h|h <;> omega
  · simp at hd

private theorem forced_sound224 {p d : ℕ} (hb : 219<p) (hs : SmallCover188 p)
    (hd : d∈forced224 9699690 (p%9699690)) : (p-d).Prime := by
  obtain ⟨t,ht,hd⟩:=Finset.mem_biUnion.mp hd
  have ht' := Finset.mem_range.mp ht
  split_ifs at hd with hc
  · obtain ⟨a,ha,hd'⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨b,hb',hB,hC⟩:=hs t (by omega)
    have hsplit : ∃ c≤t, c≤t-c ∧ (p-2*c).Prime ∧ (p-2*(t-c)).Prime := by
      by_cases h : b≤t-b
      · exact ⟨b,hb',h,hB,hC⟩
      · exact ⟨t-b,by omega,by omega,hC,by simpa only [show t-(t-b)=b by omega] using hB⟩
    obtain ⟨c,hct,hco,hcp,hdp⟩:=hsplit
    have E:=offset_coprime188 (by decide : 200≤9699690) (dvd_refl _)
        (by omega : 19+2*c<p) (by omega) hcp
    have F:=offset_coprime188 (by decide : 200≤9699690) (dvd_refl _)
        (by omega : 19+2*(t-c)<p) (by omega) hdp
    have e : Nat.gcd ((p%9699690+9699690-2*c)%9699690) 9699690=1 := E
    have f : Nat.gcd ((p%9699690+9699690-2*(t-c))%9699690) 9699690=1 := F
    have hc' : c∈unordered224 9699690 (p%9699690) t :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hco,by simp[pair188,e,f]⟩
    obtain ⟨u,hu⟩:=Finset.card_eq_one.mp hc
    rw[hu,Finset.mem_singleton] at ha hc'
    have hEq : a=c := ha.trans hc'.symm
    rw[hEq] at hd'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd'
    rcases hd' with h|h
    · simpa only [h] using hcp
    · simpa only [h] using hdp
  · simp at hd

private def modulus224 (M : ℕ) (S : Finset ℕ) : ℕ := M * ∏ l∈S,l

private def mask224 (M r : ℕ) (D S : Finset ℕ) : Finset ℕ :=
  (Finset.range (modulus224 M S)).filter
    (fun x => x%M=r ∧ ∀ l∈S,∀ d∈D,x%l≠d)

private theorem mask_card224 {M r : ℕ} {D S : Finset ℕ} (hM : 0<M)
    (hD : ∀ d∈D,d≤200)
    (hS : ∀ l∈S,l.Prime ∧ 200<l ∧ M.Coprime l) :
    (mask224 M r D S).card≤∏ l∈S,(l-D.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    calc
      (mask224 M r D ∅).card ≤ ({r}:Finset ℕ).card := by
        apply Finset.card_le_card
        intro x hx
        have h := Finset.mem_filter.mp hx
        have hlt : x<M := by simpa [modulus224] using Finset.mem_range.mp h.1
        exact Finset.mem_singleton.mpr (by simpa [Nat.mod_eq_of_lt hlt] using h.2.1)
      _=1:=Finset.card_singleton _
  | @insert l S hl ih =>
    let P:=modulus224 M S
    have hL:=hS l (Finset.mem_insert_self _ _)
    have hOld : ∀ k∈S,k.Prime ∧ 200<k ∧ M.Coprime k :=
      fun k hk=>hS k (Finset.mem_insert_of_mem hk)
    have hPS : P.Coprime l := by
      dsimp[P,modulus224]
      apply Nat.Coprime.mul_left
      · exact hL.2.2
      · apply Nat.coprime_prod_left_iff.mpr
        intro k hk
        exact (Nat.coprime_primes (hOld k hk).1 hL.1).mpr (by intro h;subst k;exact hl hk)
    have hProd : modulus224 M (insert l S)=P*l := by
      simp only [modulus224,Finset.prod_insert hl,P]
      ring
    let T:=mask224 M r D S ×ˢ (Finset.range l \ D)
    let f:=fun x:ℕ=>(x%P,x%l)
    have hMap : ∀ x∈mask224 M r D (insert l S), f x∈T := by
      intro x hx
      obtain ⟨hxRange,hxr,hxD⟩:=Finset.mem_filter.mp hx
      have hmd : M∣P := dvd_mul_right _ _
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_,?_,?_⟩,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      · apply Finset.mem_range.mpr
        have hPos : 0<P := Nat.mul_pos hM (Finset.prod_pos fun k hk => (hOld k hk).1.pos)
        exact Nat.mod_lt _ hPos
      · rw[Nat.mod_mod_of_dvd _ hmd]
        exact hxr
      · intro k hk d hd
        have hkd : k∣P := dvd_trans (Finset.dvd_prod_of_mem id hk) (dvd_mul_left _ _)
        rw[Nat.mod_mod_of_dvd _ hkd]
        exact hxD k (Finset.mem_insert_of_mem hk) d hd
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hL.1.pos)
      · intro H
        exact hxD l (Finset.mem_insert_self _ _) (x%l) H rfl
    have hInj : Set.InjOn f (↑(mask224 M r D (insert l S))) := by
      intro x hx y hy h
      have e:=congrArg Prod.fst h
      have g:=congrArg Prod.snd h
      have E : x≡y [MOD P*l] := (Nat.modEq_and_modEq_iff_modEq_mul hPS).mp ⟨e,g⟩
      have hX: x<P*l := by
        rw[←hProd]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hY: y<P*l := by
        rw[←hProd]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      change x%(P*l)=y%(P*l) at E
      simpa only [Nat.mod_eq_of_lt hX,Nat.mod_eq_of_lt hY] using E
    have hSubset : D⊆Finset.range l :=
      fun d hd => Finset.mem_range.mpr (by have H:=hD d hd;omega)
    calc
      (mask224 M r D (insert l S)).card ≤ T.card :=
        Finset.card_le_card_of_injOn f hMap hInj
      _=(mask224 M r D S).card*(l-D.card):=by
        dsimp[T]
        rw[Finset.card_product,Finset.card_sdiff_of_subset hSubset,Finset.card_range]
      _≤(∏ k∈S,(k-D.card))*(l-D.card):=Nat.mul_le_mul_right _ (ih hOld)
      _=∏ k∈insert l S,(k-D.card):=by rw[Finset.prod_insert hl,Nat.mul_comm]

private theorem modulus_pos224 {M : ℕ} {S : Finset ℕ}
    (hM : 0<M) (hS : ∀ l∈S,l.Prime) : 0 < modulus224 M S :=
  Nat.mul_pos hM (Finset.prod_pos fun l hl => (hS l hl).pos)

private theorem avoids_forced224 {p d l : ℕ} (hL : l.Prime) (hd : d≤200)
    (hl : 200<l) (hb : l+200<p) (hp : (p-d).Prime) : p%l≠d := by
  intro h
  have E : p≡d [MOD l] := by
    change p%l=d%l
    simpa only [Nat.mod_eq_of_lt (by omega : d<l)] using h
  have Z : p-d≡d-d [MOD l] :=
    E.sub (by omega) (by omega) (Nat.ModEq.refl _)
  have hz : (p-d)%l=0 := by simpa [Nat.ModEq] using Z
  exact large_prime_mod_ne_zero hp hL.two_le (by omega) hz

private def allMasks224 (R : Finset ℕ) (S : Finset ℕ) : Finset ℕ :=
  R.biUnion (fun r => mask224 9699690 r (forced224 9699690 r) S)

/-- The adaptive forced pattern gives a product sieve for any finite
set of additional primes above 200, with no fixed upper bound on them. -/
private theorem adaptive_card224 (R S : Finset ℕ)
    (hS : ∀ l∈S,l.Prime ∧ 200<l ∧ (9699690:ℕ).Coprime l) :
    (allMasks224 R S).card≤∑ r∈R,∏ l∈S,(l-(forced224 9699690 r).card) := by
  calc
    (allMasks224 R S).card≤∑ r∈R,(mask224 9699690 r (forced224 9699690 r) S).card :=
      Finset.card_biUnion_le
    _≤_:=Finset.sum_le_sum (fun r _=>mask_card224 (by decide)
      (fun d hd=>forced_bound224 hd) hS)

private theorem adaptive_residue224 {p L : ℕ} {R S : Finset ℕ}
    (hp : p.Prime) (hg : goldbachUpTo p) (hL : 219≤L) (hb : L<p)
    (hR : p%9699690∈R)
    (hS : ∀ l∈S,l.Prime ∧ 200<l ∧ l+200≤L) :
    p%modulus224 9699690 S∈allMasks224 R S := by
  let P:=modulus224 9699690 S
  have hP : 0<P := modulus_pos224 (by decide) (fun l hl=>(hS l hl).1)
  apply Finset.mem_biUnion.mpr
  refine ⟨p%9699690,hR,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),?_,?_⟩⟩
  · exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  · intro l hl d hd
    have hld : l∣P := dvd_trans (Finset.dvd_prod_of_mem id hl) (dvd_mul_left _ _)
    change p%P%l≠d
    rw[Nat.mod_mod_of_dvd _ hld]
    obtain ⟨hPrime,hBig,hSmall⟩:=hS l hl
    exact avoids_forced224 hPrime (forced_bound224 hd) hBig (by omega)
      (forced_sound224 (by omega) (cover_from_goldbach188 hp (by omega) hg) hd)

private theorem endpoint_count_adaptive_generic224 (R S : Finset ℕ) (L N : ℕ)
    (hL : 219≤L)
    (hS : ∀ l∈S,l.Prime ∧ 200<l ∧ (9699690:ℕ).Coprime l ∧ l+200≤L)
    (hR : ∀ p : ℕ,p.Prime → L<p → goldbachUpTo p → p%9699690∈R) :
    endpointCount188 N≤L+1+
      (∑ r∈R,∏ l∈S,(l-(forced224 9699690 r).card))*
      (N/modulus224 9699690 S+1) := by
  classical
  let P:=modulus224 9699690 S
  let E:Finset ℕ:=(Finset.range (N+1)).filter (fun p=>p.Prime∧goldbachUpTo p)
  let A:=E.filter (fun p=>¬L<p)
  let B:=E.filter (fun p=>L<p)
  let T:=allMasks224 R S ×ˢ Finset.range (N/P+1)
  have hA:A.card≤L+1:=by
    calc
      A.card≤(Finset.range (L+1)).card:=by
        apply Finset.card_le_card
        intro p hp
        have h:¬L<p:=(Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      _=L+1:=Finset.card_range _
  let f:=fun p:ℕ=>(p%P,p/P)
  have hMap:∀ p∈B,f p∈T:=by
    intro p hp
    obtain ⟨hP,hBig⟩:=Finset.mem_filter.mp hp
    obtain ⟨hRange,hPrime,hGold⟩:=Finset.mem_filter.mp hP
    have H:=adaptive_residue224 hPrime hGold hL hBig (hR p hPrime hBig hGold)
      (fun l hl=>⟨(hS l hl).1,(hS l hl).2.1,(hS l hl).2.2.2⟩)
    have hN:p≤N:=by have J:=Finset.mem_range.mp hRange;omega
    exact Finset.mem_product.mpr ⟨H,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hN))⟩
  have hInj:Set.InjOn f (↑B):=by
    intro p hp q hq h
    have E:=congrArg Prod.fst h
    have F:=congrArg Prod.snd h
    dsimp[f] at E F
    have H:=Nat.mod_add_div p P
    rw[E,F,Nat.mod_add_div] at H
    exact H.symm
  have hB:B.card≤T.card:=Finset.card_le_card_of_injOn f hMap hInj
  have hT:T.card≤(∑ r∈R,∏ l∈S,(l-(forced224 9699690 r).card))*(N/P+1):=by
    dsimp[T]
    rw[Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (adaptive_card224 R S
      (fun l hl=>⟨(hS l hl).1,(hS l hl).2.1,(hS l hl).2.2.1⟩))
  have hPart:=Finset.card_filter_add_card_filter_not (s:=E) (fun p=>L<p)
  change B.card+A.card=E.card at hPart
  change E.card≤L+1+
    (∑ r∈R,∏ l∈S,(l-(forced224 9699690 r).card))*(N/P+1)
  omega

/-- For every additional finite set of primes greater than 200 we
obtain a residue-dependent product bound for the endpoint count.
The modulus is the primorial through 19 times their product. -/
theorem endpoint_count_adaptive224 (S : Finset ℕ) (L N : ℕ)
    (hL : 219≤L)
    (hS : ∀ l∈S,l.Prime ∧ 200<l ∧ (9699690:ℕ).Coprime l ∧ l+200≤L) :
    endpointCount188 N≤L+1+
      (∑ r∈allow19218.toFinset,∏ l∈S,(l-(forced224 9699690 r).card))*
      (N/modulus224 9699690 S+1) :=
  endpoint_count_adaptive_generic224 allow19218.toFinset S L N hL hS
    (fun p hp hb hg=>List.mem_toFinset.mpr (goldbach_sieve218 hp (by omega) hg))


/-- In residue class 199, eventually some upper-half Goldbach sum is missed
by every pair of allowed deficits, even with the forced prime pattern. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 199 → p % 9699690∈allow19218 →
    (∀ d∈forced224 9699690 (p%9699690), (p-d).Prime) →
    (∀ d ∈ ({0, 1, 3, 4, 10, 13} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

/-- In residue class 109 the forced prime predecessors include deficits
6, 10, 13 and 15 in addition to the quartet. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 109 → p % 9699690∈allow19218 →
    (∀ d∈forced224 9699690 (p%9699690), (p-d).Prime) →
    (∀ d ∈ ({0, 1, 3, 4, 6, 10, 13, 15} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

/-- In residue class 19 the forced prime predecessors include deficits
9, 10, 15, 16 and 19 in addition to the quartet. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 19 → p % 9699690∈allow19218 →
    (∀ d∈forced224 9699690 (p%9699690), (p-d).Prime) →
    (∀ d ∈ ({0, 1, 3, 4, 9, 10, 15, 16, 19} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301776.main := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  apply (Set.finite_Iic (max 219 (max A (max B C)))).subset
  intro p hp
  obtain ⟨prime, goldbach⟩ := hp
  change p ≤ max 219 (max A (max B C))
  by_contra! hlarge
  have hbase : 53 < p := by omega
  have hAllowed:=goldbach_sieve218 prime (by omega) goldbach
  obtain ⟨hTwo, hSix, hEight⟩ := quartet prime (by omega) goldbach
  have hForced : ∀ d∈forced224 9699690 (p%9699690), (p-d).Prime :=
    fun _ hd=>forced_sound224 (by omega) (cover_from_goldbach188 prime (by omega) goldbach) hd
  obtain ⟨t, ht, hgap⟩ : ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime) := by
    rcases quartet_residue prime (by omega) hTwo hSix hEight with hr | hr | hr
    · exact hA p (by omega) hr hAllowed hForced (pattern199 prime goldbach hbase hr hTwo hSix hEight)
    · exact hB p (by omega) hr hAllowed hForced (pattern109 prime goldbach hbase hr hTwo hSix hEight)
    · exact hC p (by omega) hr hAllowed hForced (pattern19 prime goldbach hbase hr hTwo hSix hEight)
  obtain ⟨a, ha, hap, hbp⟩ := deficit_representation prime ht goldbach
  exact hgap a ha ⟨hap, hbp⟩

end OMA.R_oeis_a301776_R2
