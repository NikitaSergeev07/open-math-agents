import OMAStatements.S_sierpinski_pentagon_cycle_entry_conjecture
/-
Quantitative all-depth descent obstruction for the Sierpinski pentagon map.
Source Ilakkuvaselvi Manoharan, Twelve Fractal-Inspired Collatz-Type Maps (2026), DOI 10.5281/zenodo.25028717.
Credit @PaulClark4AWC for R1 #355088 and its seventeen residue classes; @NikitaSergeev07 for the exact coefficient first moment and quantitative bound.
The finite stopping-time argument is in the spirit of Terras/Everett; no claim to a new general Collatz density theorem. New: exact additive intercept and per-branch integer budget (0,7,20,8,82), a linear finite-prefix cutoff n>29k+74 rather than the earlier exponential cutoff, an improved finite stopping-time count with linear additive term, and sharper adaptive/linear exact-ratio descent certificates with a bounded witness index. New R219: any positive periodic point of period at most 156 reaches 2. At a minimum of such a cycle the positive modulus-coefficient gap bounds n by 432117; the residual classes are checked for a strict descent within 25 steps. This globally excludes competing short cycles well beyond the published period-six arithmetic audit, not merely starts in a bounded interval. R228 introduces reverse residue cylinders whose inverse stride is
smaller than their target stride. A least counterexample must avoid
all 165 pairwise disjoint reverse classes (102061 residues modulo
3^12); at every forward iterate in such a class it must satisfy the
exact affine lower bound c*n+5^j*r <= 5^j*T^k(n)+c*x.
The new inverse-cylinder matching theorem applies whenever the
forward stride is divisible by the reverse coefficient: no mixed
modulus refinement is then necessary. Six entire residue classes
modulo 15625 are excluded by this mechanism using the inverse of
the slope-nine branch; their mixed modulus 421875 gives 130 new
classes relative to R223. R237 uses reverse suffix budgets at a minimum, giving 10*(5^k-C)*n <= 5^k*(82*k-23*e) for every no-descent prefix and half-slope cutoff n>10k+10. The period proof uses two exact rational approximants and only sixteen exceptional exact gaps to exclude competing positive cycles of period <=1298. Universal cycle entry remains open.
-/
open scoped BigOperators
open Function
namespace Pentagon189

open OMA.S_sierpinski_pentagon_cycle_entry_conjecture

private def slope (n : ℕ) : ℕ := a ⟨n % 5, Nat.mod_lt n (by decide)⟩

private theorem slope_mod (n : ℕ) : slope n = slope (n % 5) := by
  simp [slope]

private theorem slope_cases (n : ℕ) : slope n = 1 ∨ slope n = 3 ∨ slope n = 9 := by
  rw [slope_mod n]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases (n % 5) <;> decide

private theorem slope_le (n : ℕ) : slope n ≤ 9 := by
  rcases slope_cases n with h|h|h <;> omega

private theorem slope_not_dvd (n : ℕ) : ¬ 5 ∣ slope n := by
  rcases slope_cases n with h|h|h <;> rw [h] <;> decide

private theorem T_shift (n q : ℕ) : T (n + 5*q) = T n + slope n*q := by
  have hm : (n+5*q)%5=n%5 := by omega
  have hd : (n+5*q)/5=n/5+q := by omega
  simp only [T, hm, hd, slope]
  ring

private theorem slope_shift (n q : ℕ) : slope (n+5*q)=slope n := by
  unfold slope
  have hm : (n+5*q)%5=n%5 := by omega
  simp only [hm]

private def coeff : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => slope n * coeff k (T n)

theorem coeff_last (k n : ℕ) : coeff (k+1) n = coeff k n * slope (T^[k] n) := by
  induction k generalizing n with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, ih, Function.iterate_succ_apply, coeff]
    ring

theorem coeff_not_dvd (k n : ℕ) : ¬ 5 ∣ coeff k n := by
  induction k generalizing n with
  | zero => norm_num [coeff]
  | succ k ih =>
    rw [coeff]
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h | h
    · exact slope_not_dvd n h
    · exact ih _ h

/-- All base-five residue cylinders have exactly affine iterates. -/
theorem affine_cylinder (k n q : ℕ) :
    T^[k] (n+5^k*q) = T^[k] n + coeff k n*q ∧
    coeff k (n+5^k*q)=coeff k n := by
  induction k generalizing n q with
  | zero => simp [coeff]
  | succ k ih =>
    have E : n+5^(k+1)*q=n+5*(5^k*q) := by rw [pow_succ]; ring
    rw [E, Function.iterate_succ_apply, Function.iterate_succ_apply,
      T_shift, coeff, coeff, slope_shift]
    have F : T n+slope n*(5^k*q)=T n+5^k*(slope n*q) := by ring
    rw [F]
    obtain ⟨hT,hC⟩ := ih (T n) (slope n*q)
    rw [hT]
    constructor
    · ring
    · rw [T_shift,F,hC]

private theorem T_bound (n : ℕ) : 5*T n ≤ slope n*n+45 := by
  let r := n%5
  let q := n/5
  have E : n=5*q+r := by dsimp [r,q]; omega
  have hB : b ⟨r, Nat.mod_lt n (by decide)⟩ ≤ 9 :=
    (show ∀ i : Fin 5, b i ≤ 9 by decide) _
  have F : T n = slope n*q+b ⟨r, Nat.mod_lt n (by decide)⟩ := rfl
  rw [F]
  have hN := congrArg (fun x : ℕ => slope n*x) E
  nlinarith only[hN,hB,Nat.zero_le (slope n*r)]

/-- Explicit intercept bound, sufficient for a uniform finite counting estimate. -/
theorem iterate_bound (k n : ℕ) : 5^k * T^[k] n ≤ coeff k n*n+45*10^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_last, pow_succ, pow_succ]
    have h := Nat.mul_le_mul_right (5^k) (T_bound (T^[k] n))
    have hj := Nat.mul_le_mul_left (slope (T^[k] n)) ih
    have hl := Nat.mul_le_mul_right (45*10^k) (slope_le (T^[k] n))
    have he : 5^k ≤ 10^k := Nat.pow_le_pow_left (by decide) _
    nlinarith only [h,hj,hl,he]

/-- Every large starting value which does not descend by step k has
a coefficient at least half the denominator 5^k. -/
theorem large_no_descent (k n : ℕ) (hn : 90*2^k < n) (h : n ≤ T^[k] n) :
    5^k ≤ 2*coeff k n := by
  have B := iterate_bound k n
  have C := Nat.mul_le_mul_left (5^k) h
  have E : 10^k=5^k*2^k := by rw [←mul_pow]; norm_num
  rw [E] at B
  by_contra! hC
  have hP : (2*coeff k n)*n < 5^k*n := Nat.mul_lt_mul_of_pos_right hC (by omega)
  have hQ : 5^k*(90*2^k) < 5^k*n := Nat.mul_lt_mul_of_pos_left hn (by positivity)
  nlinarith only[B,C,hP,hQ]
/-- Sampling one full cylinder at each of its five lifts visits
each next residue exactly once, since the current coefficient is coprime to five. -/
private theorem slope_sum5 (c d : ℕ) (h : ¬ 5 ∣ d) :
    (∑ j ∈ Finset.range 5, slope (c+d*j)) = 17 := by
  let c0 : Fin 5 := ⟨c%5, Nat.mod_lt c (by decide)⟩
  let d0 : Fin 5 := ⟨d%5, Nat.mod_lt d (by decide)⟩
  have hd0 : d0.val ≠ 0 := by
    intro hz
    exact h (Nat.dvd_of_mod_eq_zero hz)
  have hc : ∀ x y : Fin 5, y.val ≠ 0 →
      (∑ j ∈ Finset.range 5, slope (x.val+y.val*j)) = 17 := by decide
  calc
    _ = ∑ j ∈ Finset.range 5, slope (c0.val+d0.val*j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [slope_mod (c+d*j), slope_mod (c0.val+d0.val*j)]
      congr 1
      dsimp [c0,d0]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = 17 := hc c0 d0 hd0

private theorem sum_lift (k n : ℕ) :
    (∑ j ∈ Finset.range 5, coeff (k+1) (n+5^k*j)) = coeff k n*17 := by
  calc
    _ = ∑ j ∈ Finset.range 5, coeff k n * slope (T^[k] n + coeff k n*j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [coeff_last, (affine_cylinder k n j).1, (affine_cylinder k n j).2]
    _ = _ := by
      rw [←Finset.mul_sum,slope_sum5 _ _ (coeff_not_dvd k n)]

private theorem sum_range_block (M : ℕ) (hM : 0 < M) (f : ℕ → ℕ) :
    (∑ n ∈ Finset.range (M*5), f n) =
    ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range 5, f (r+M*j) := by
  rw [←Finset.sum_product (Finset.range M) (Finset.range 5) (fun p : ℕ×ℕ => f (p.1+M*p.2))]
  apply Finset.sum_bij'
    (fun n _ => (n%M,n/M))
    (fun p _ => p.1+M*p.2)
  · intro n hn
    rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
    exact ⟨Nat.mod_lt n hM,(Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using Finset.mem_range.mp hn)⟩
  · intro p hp
    obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hr hj ⊢
    have H := Nat.mul_le_mul_left M (show p.2+1 ≤ 5 by omega)
    rw [mul_add,mul_one] at H
    omega
  · intro n hn
    exact Nat.mod_add_div n M
  · intro p hp
    obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hr hj
    apply Prod.ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · simp [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr]
  · intro n hn
    rw [Nat.mod_add_div]

/-- Exact first moment of the affine coefficient over *all* cylinders
at arbitrary depth, not just a finite enumeration of residue classes. -/
theorem sum_coeff (k : ℕ) :
    (∑ n ∈ Finset.range (5^k), coeff k n) = 17^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [pow_succ, sum_range_block _ (by positivity)]
    simp_rw [sum_lift]
    rw [←Finset.sum_mul, ih, pow_succ]

private def badCount (k : ℕ) : ℕ :=
  ((Finset.range (5^k)).filter (fun n => n ≤ T^[k] n)).card

/-- Explicit sublinear upper bound for starting values whose kth iterate
has not fallen below the start. In particular every never-descending
starting value is counted. -/
theorem quantitative_filter (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n : ℕ, P n → 90*2^k < n → 5^k ≤ 2*coeff k n) :
    5^k * ((Finset.range (5^k)).filter P).card ≤ 5^k*(90*2^k+1)+2*17^k := by
  let U := Finset.range (5^k)
  let B := U.filter P
  let L := B.filter (fun n => 90*2^k < n)
  let S := B.filter (fun n => ¬90*2^k < n)
  have hSL : S.card ≤ 90*2^k+1 := by
    calc
      S.card ≤ (Finset.range (90*2^k+1)).card := by
        apply Finset.card_le_card
        intro n hn
        exact Finset.mem_range.mpr (by have H := (Finset.mem_filter.mp hn).2; omega)
      _ = _ := Finset.card_range _
  have hL : 5^k*L.card ≤ 2*17^k := by
    have hSub : L⊆U := fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = ∑ n ∈ L, 5^k := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ L, 2*coeff k n := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := (Finset.mem_filter.mp hn).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        exact hP n h2 h1
      _ ≤ ∑ n ∈ U, 2*coeff k n := Finset.sum_le_sum_of_subset_of_nonneg hSub (by intro n hn hnot; exact Nat.zero_le _)
      _ = _ := by rw [←Finset.mul_sum]; dsimp [U]; rw [sum_coeff]
  have hSplit : L.card+S.card=B.card := Finset.card_filter_add_card_filter_not (s:=B) _
  change 5^k*B.card ≤ _
  rw [←hSplit,mul_add]
  exact Nat.add_le_add hL (Nat.mul_le_mul_left _ hSL) |>.trans_eq (Nat.add_comm _ _)

/-- The kth iterate, regardless of earlier descent, can remain above its
start for at most a sublinear number of starts below 5^k. -/
theorem quantitative_descent (k : ℕ) :
    5^k * badCount k ≤ 5^k*(90*2^k+1)+2*17^k :=
  quantitative_filter k (fun n => n ≤ T^[k] n) (fun n h hn => large_no_descent k n hn h)
/-- For any starting value that never descends, the first-moment obstruction
must hold at every depth for which the explicit intercept is still small. -/
private def HighSlope (n : ℕ) : Prop :=
  ∀ k : ℕ, 90*2^k < n → 5^k ≤ 2*coeff k n

theorem no_descent_high (n : ℕ) (h : ∀ k : ℕ, n ≤ T^[k] n) : HighSlope n := by
  intro k hk
  exact large_no_descent k n hk (h k)


/-- The residual high-coefficient test is itself finite and decidable at
any given n: once k ≥ n, the intercept threshold is already larger. -/
theorem highSlope_finite (n : ℕ) : HighSlope n ↔
    ∀ k ≤ n, 90*2^k < n → 5^k ≤ 2*coeff k n := by
  constructor
  · intro h k hk; exact h k
  · intro h k hk
    have H : k ≤ n := by
      by_contra! hkn
      have E : n < 2^k := by
        have L : k < 2^k := Nat.lt_two_pow_self
        omega
      omega
    exact h k H hk

private noncomputable def highCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter HighSlope).card

/-- The explicit necessary test defining the remaining hypotheses has
zero-density support, not merely the actual never-descending starts. -/
theorem high_count_bound (N k : ℕ) (hN : N ≤ 5^k) :
    5^k * highCount N ≤ 5^k*(90*2^k+1)+2*17^k := by
  classical
  have H : highCount N ≤ highCount (5^k) := by
    unfold highCount
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn1).trans_le hN),hn2⟩
  exact (Nat.mul_le_mul_left _ H).trans (quantitative_filter k HighSlope (fun n hn => hn k))

/-- All never-descending starts up to the specified threshold are counted
by the explicit upper bound (the property uses every depth). -/
private noncomputable def exceptionalCount (N : ℕ) : ℕ := by
  classical
  exact (Finset.range N |>.filter (fun n => ∀ k : ℕ, n ≤ T^[k] n)).card

theorem exceptional_count_bound (N k : ℕ) (hN : N ≤ 5^k) :
    5^k * exceptionalCount N ≤ 5^k*(90*2^k+1)+2*17^k := by
  classical
  have H : exceptionalCount N ≤ badCount k := by
    unfold exceptionalCount badCount
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn1).trans_le hN),hn2 k⟩
  exact (Nat.mul_le_mul_left _ H).trans (quantitative_descent k)

/-- Quantitatively, the exceptional fraction along whole powers of five
vanishes; the finite integer bound above also applies to every partial block. -/
theorem rare_highSlope :
    Filter.Tendsto (fun k : ℕ => (highCount (5^k) : ℝ) / (5:ℝ)^k)
      Filter.atTop (nhds 0) := by
  have hLim1 : Filter.Tendsto (fun k : ℕ => (2/5:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim2 : Filter.Tendsto (fun k : ℕ => (1/5:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim3 : Filter.Tendsto (fun k : ℕ => (17/25:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim : Filter.Tendsto (fun k : ℕ => 90*(2/5:ℝ)^k+(1/5:ℝ)^k+2*(17/25:ℝ)^k)
      Filter.atTop (nhds 0) := by
    simpa using ((hLim1.const_mul 90).add hLim2).add (hLim3.const_mul 2)
  apply squeeze_zero (fun k => by positivity) _ hLim
  intro k
  have H := high_count_bound (5^k) k le_rfl
  have HR : (5:ℝ)^k*(highCount (5^k):ℝ) ≤
      (5:ℝ)^k*(90*(2:ℝ)^k+1)+2*(17:ℝ)^k := by exact_mod_cast H
  have hPos : 0 < (5:ℝ)^k := by positivity
  rw [div_pow, div_pow, div_pow]
  have E : (25:ℝ)^k=(5:ℝ)^k*(5:ℝ)^k := by rw [←mul_pow];norm_num
  rw [E]
  field_simp
  simp only [one_pow]
  nlinarith only [HR]

/-- A stronger multiplicative bound on every prefix when the orbit
has not yet fallen below its fixed positive starting value. -/
theorem persistent_bound (n k : ℕ) (h : ∀ j < k, n ≤ T^[j] n) :
    (5*n)^k * T^[k] n ≤ coeff k n * (n+45)^k * n := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    let t := T^[k] n
    let a0 := slope t
    have ht : n ≤ t := h k (by omega)
    have ha : 1 ≤ a0 := by
      dsimp [a0]; rcases slope_cases t with h|h|h <;> omega
    have h1 := Nat.mul_le_mul_right n (T_bound t)
    have h2 : n ≤ a0*t := ht.trans (by
      have E := Nat.mul_le_mul_right t ha
      simpa using E)
    have h3 : 5*n*T t ≤ a0*(n+45)*t := by
      change 5*T t*n ≤ (a0*t+45)*n at h1
      nlinarith only [h1,h2]
    have hI := ih (fun j hj => h j (by omega))
    rw [Function.iterate_succ_apply', coeff_last, pow_succ, pow_succ]
    change (5*n)^k*(5*n)*T t ≤ coeff k n*a0*((n+45)^k*(n+45))*n
    calc
      _ = (5*n)^k*(5*n*T t) := by ring
      _ ≤ (5*n)^k*(a0*(n+45)*t) := Nat.mul_le_mul_left _ h3
      _ = (a0*(n+45))*((5*n)^k*t) := by ring
      _ ≤ (a0*(n+45))*(coeff k n*(n+45)^k*n) := Nat.mul_le_mul_left _ hI
      _ = _ := by ring

/-- Unlike the finite high-slope screen, this necessary bound survives
at arbitrarily large depth for each individual positive start. -/
private def PersistentSlope (n : ℕ) : Prop :=
  ∀ k : ℕ, (5*n)^k ≤ coeff k n*(n+45)^k

theorem no_descent_persistent (n : ℕ) (hn : 0 < n)
    (h : ∀ k : ℕ, n ≤ T^[k] n) : PersistentSlope n := by
  intro k
  have E := persistent_bound n k (fun j _ => h j)
  have H := (Nat.mul_le_mul_left ((5*n)^k) (h k)).trans E
  by_contra! hbad
  exact (Nat.mul_lt_mul_of_pos_right hbad hn).not_ge H

private theorem highCount_mono {N M : ℕ} (h : N ≤ M) : highCount N ≤ highCount M := by
  classical
  unfold highCount
  apply Finset.card_le_card
  intro n hn
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le h),h2⟩

/-- Natural density zero on every interval [0,N), not only the
subsequence N=5^k. -/
theorem highSlope_density_zero :
    Filter.Tendsto (fun N : ℕ => (highCount N : ℝ)/(N : ℝ))
      Filter.atTop (nhds 0) := by
  let K : ℕ → ℕ := fun N => Nat.log 5 N + 1
  have hK : Filter.Tendsto K Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [Filter.eventually_ge_atTop (5^m)] with N hN
    have hn : N ≠ 0 := by
      have H : 0 < 5^m := by positivity
      omega
    have H := (Nat.le_log_iff_pow_le (by decide : 1 < 5) hn).2 hN
    dsimp [K]; omega
  have hLim : Filter.Tendsto (fun N : ℕ => 5*((highCount (5^(K N)):ℝ)/(5:ℝ)^(K N)))
      Filter.atTop (nhds 0) := by simpa using (rare_highSlope.comp hK).const_mul 5
  apply squeeze_zero (fun N => by positivity) _ hLim
  intro N
  by_cases hn : N=0
  · subst N; simp; positivity
  have hN : N ≤ 5^(K N) := (Nat.lt_pow_succ_log_self (by decide : 1 < 5) N).le
  have hP : (5:ℝ)^(K N) ≤ 5*(N:ℝ) := by
    have H := Nat.mul_le_mul_left 5 (Nat.pow_log_le_self 5 hn)
    dsimp [K]; rw [pow_succ]
    exact_mod_cast (by simpa [mul_comm] using H : (5:ℕ)^Nat.log 5 N*5 ≤ 5*N)
  have hp0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp1 : 0 < (5:ℝ)^(K N) := by positivity
  calc
    _ ≤ (highCount (5^(K N)):ℝ)/(N:ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast highCount_mono hN) hp0.le
    _ ≤ _ := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ hp0 hp1).2
      have E := mul_le_mul_of_nonneg_left hP (show 0 ≤ (highCount (5^(K N)):ℝ) by positivity)
      nlinarith only[E]

/-- The iterate itself has a uniform mean upper bound at every depth:
the affine coefficient contributes exactly 17^k and the additive
intercept contributes at most 45*10^k across the whole block. -/
theorem sum_iterates (k : ℕ) :
    (∑ n ∈ Finset.range (5^k), T^[k] n) ≤ 17^k+45*10^k := by
  have E : 10^k=5^k*2^k := by rw [←mul_pow];norm_num
  have hPoint : ∀ n < 5^k, T^[k] n ≤ coeff k n+45*2^k := by
    intro n hn
    have H := iterate_bound k n
    rw [E] at H
    have hA := Nat.mul_le_mul_left (coeff k n) hn.le
    have hh : 5^k*T^[k] n ≤ 5^k*(coeff k n+45*2^k) := by nlinarith only[H,hA]
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left h (show 0 < 5^k by positivity)).not_ge hh
  calc
    _ ≤ ∑ n ∈ Finset.range (5^k), (coeff k n+45*2^k) :=
      Finset.sum_le_sum (fun n hn => hPoint n (Finset.mem_range.mp hn))
    _ = _ := by
      rw [Finset.sum_add_distrib,sum_coeff,Finset.sum_const,Finset.card_range,E]
      simp only [nsmul_eq_mul, Nat.cast_id]
      ring

/-- A threshold-independent counting theorem: for every B, at most
(17^k+45*10^k)/B starting values below 5^k can still have an image ≥B. -/
theorem image_tail_bound (k B : ℕ) :
    B*((Finset.range (5^k)).filter (fun n => B ≤ T^[k] n)).card ≤ 17^k+45*10^k := by
  let U := Finset.range (5^k)
  let V := U.filter (fun n => B ≤ T^[k] n)
  change B*V.card≤_
  calc
    _ = ∑ n ∈ V, B := by simp [Nat.mul_comm]
    _ ≤ ∑ n ∈ V, T^[k] n := Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ U, T^[k] n :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).1)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := sum_iterates k

private def largeImageCount (k : ℕ) : ℕ :=
  ((Finset.range (5^k)).filter (fun n => 4^k ≤ T^[k] n)).card

/-- A quantitative power contraction for almost all starts in whole
blocks: the proportion with kth image ≥4^k tends to zero.
This conclusion is stronger than merely falling below the start for
all starts in the upper part of each block. -/
theorem large_image_density_zero :
    Filter.Tendsto (fun k : ℕ => (largeImageCount k : ℝ)/(5:ℝ)^k)
      Filter.atTop (nhds 0) := by
  have hLim1 : Filter.Tendsto (fun k : ℕ => (17/20:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim2 : Filter.Tendsto (fun k : ℕ => (10/20:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim : Filter.Tendsto (fun k : ℕ => (17/20:ℝ)^k+45*(10/20:ℝ)^k)
      Filter.atTop (nhds 0) := by simpa using hLim1.add (hLim2.const_mul 45)
  apply squeeze_zero (fun k => by positivity) _ hLim
  intro k
  have h : 4^k*largeImageCount k≤17^k+45*10^k := image_tail_bound k (4^k)
  have HR : (4:ℝ)^k*(largeImageCount k:ℝ) ≤ (17:ℝ)^k+45*(10:ℝ)^k := by exact_mod_cast h
  have e : (20:ℝ)^k=(4:ℝ)^k*(5:ℝ)^k := by rw [←mul_pow];norm_num
  rw [div_pow,div_pow,e]
  field_simp
  nlinarith only [HR]
/-- The same seventeen classes as @PaulClark4AWC's R1. The certificate
below rederives that prior finite screening from the affine lemma,
instead of treating the earlier open hypotheses as known. -/
private def OpenResidue (r : ℕ) : Prop :=
  r ∈ ({51,301,551,131,256,506,86,111,136,211,336,361,386,461,486,511,586} : Finset ℕ)

private instance (r : ℕ) : Decidable (OpenResidue r) := by unfold OpenResidue; infer_instance

private def residueTest (r : ℕ) : Prop :=
    ¬ OpenResidue r →
    (∃ j : Fin 5, coeff j.val r*5^(4-j.val)<625 ∧ T^[j.val] (625+r)<625+r) ∧
    (40 < r → ∃ j : Fin 5, T^[j.val] r<r)

private instance (r : ℕ) : Decidable (residueTest r) := by unfold residueTest; infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
private theorem residue_table : ∀ r : Fin 625, residueTest r.val := by decide

private theorem residue_descent (n : ℕ) (hn : 40 < n) (hR : ¬ OpenResidue (n%625)) :
    ∃ k : ℕ, T^[k] n < n := by
  let r := n%625
  let q := n/625
  have E : n = r+625*q := by dsimp [r,q]; omega
  obtain ⟨h1,h2⟩ := residue_table ⟨r,Nat.mod_lt n (by decide)⟩ hR
  by_cases hq : q=0
  · have hn' : 40 < r := by omega
    obtain ⟨j,hj⟩ := h2 hn'
    exact ⟨j.val, by simpa [E,hq] using hj⟩
  · obtain ⟨j,hC,hT⟩ := h1
    change coeff j.val r * 5^(4-j.val) < 625 at hC
    change T^[j.val] (625+r) < 625+r at hT
    have hc : 5^j.val*5^(4-j.val)=625 := by
      rw [←pow_add,show j.val+(4-j.val)=4 by omega];decide
    have En : n=r+5^j.val*(5^(4-j.val)*q) := by
      calc
        _=r+625*q:=E
        _=r+5^j.val*(5^(4-j.val)*q):=by rw [←mul_assoc,hc]
    have E1 : 625+r=r+5^j.val*(5^(4-j.val)*1) := by rw [mul_one,hc];omega
    have HT := (affine_cylinder j.val r (5^(4-j.val)*q)).1
    have H1 := (affine_cylinder j.val r (5^(4-j.val)*1)).1
    rw [←En] at HT
    rw [←E1,mul_one] at H1
    have hQ : 1 ≤ q := by omega
    have hMul : coeff j.val r*5^(4-j.val)*q + (625-coeff j.val r*5^(4-j.val)) ≤ 625*q := by
      have hh := Nat.mul_le_mul_right (625-coeff j.val r*5^(4-j.val)) hQ
      have ee : coeff j.val r*5^(4-j.val)+(625-coeff j.val r*5^(4-j.val))=625 := by omega
      nlinarith only[hh,congrArg (fun z : ℕ => z*q) ee]
    let c := coeff j.val r*5^(4-j.val)
    have hC' : c < 625 := hC
    have H0 : T^[j.val] r+c <625+r := H1 ▸ hT
    have H2 : T^[j.val] n = T^[j.val] r+c*q := by rw [HT]; dsimp [c]; ring
    change c*q+(625-c)≤625*q at hMul
    have H3 : T^[j.val] r < r+(625-c) := by omega
    exact ⟨j.val,by omega⟩

private theorem T_pos (n : ℕ) (hn : 0 < n) : 0 < T n := by
  by_cases h : 5 ≤ n
  · have hq : 0 < n/5 := Nat.div_pos h (by decide)
    have ha : 0 < slope n := by rcases slope_cases n with h|h|h <;> omega
    change 0 < slope n*(n/5)+b _
    exact Nat.add_pos_left (Nat.mul_pos ha hq) _
  · interval_cases n <;> decide

private theorem iterate_pos (k n : ℕ) (hn : 0 < n) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos _ ih

private theorem small_table : ∀ i : Fin 41, 0 < i.val → ∃ j : Fin 12, T^[j.val] i.val=2 := by decide

theorem small_hits (n : ℕ) (hn : 0 < n) (hle : n ≤ 40) : ∃ k : ℕ, T^[k] n=2 := by
  obtain ⟨j,hj⟩ := small_table ⟨n,by omega⟩ hn
  exact ⟨j.val,hj⟩

/-- Exact per-branch additive intercept, base-three slope exponent,
and a cost paying for twice the offset divided by the slope. -/
private def offset206 (n : ℕ) : ℕ := (![0,31,29,11,41] : Fin 5 → ℕ) ⟨n%5,Nat.mod_lt n (by decide)⟩
private def weight206 (n : ℕ) : ℕ := (![0,2,1,1,0] : Fin 5 → ℕ) ⟨n%5,Nat.mod_lt n (by decide)⟩
private def cost206 (n : ℕ) : ℕ := (![0,7,20,8,82] : Fin 5 → ℕ) ⟨n%5,Nat.mod_lt n (by decide)⟩

private theorem step_data206 (n : ℕ) :
    slope n=3^weight206 n ∧ offset206 n ≤ 41 ∧ cost206 n ≤ 82 ∧
    2*offset206 n ≤ slope n*cost206 n ∧ cost206 n+37*weight206 n ≤ 82 := by
  let i : Fin 5 := ⟨n%5,Nat.mod_lt n (by decide)⟩
  have H : ∀ i : Fin 5,
      a i=3^((![0,2,1,1,0]:Fin 5→ℕ) i) ∧
      (![0,31,29,11,41]:Fin 5→ℕ) i ≤ 41 ∧
      (![0,7,20,8,82]:Fin 5→ℕ) i ≤ 82 ∧
      2*((![0,31,29,11,41]:Fin 5→ℕ) i) ≤ a i*((![0,7,20,8,82]:Fin 5→ℕ) i) ∧
      ((![0,7,20,8,82]:Fin 5→ℕ) i)+37*((![0,2,1,1,0]:Fin 5→ℕ) i) ≤ 82 := by decide
  exact H i

private theorem exact_step206 (n : ℕ) : 5*T n=slope n*n+offset206 n := by
  let i : Fin 5 := ⟨n%5,Nat.mod_lt n (by decide)⟩
  have H : ∀ i : Fin 5,
      a i*i.val+((![0,31,29,11,41]:Fin 5→ℕ) i)=5*b i := by decide
  have E : n%5+5*(n/5)=n := Nat.mod_add_div n 5
  have h := H i
  change slope n*(n%5)+offset206 n=5*b i at h
  change 5*(slope n*(n/5)+b i)=slope n*n+offset206 n
  nlinarith only[h,congrArg (fun q:ℕ=>slope n*q) E]

private def exponent206 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => exponent206 k n+weight206 (T^[k] n)

private def budget206 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => budget206 k n+cost206 (T^[k] n)

private def intercept206 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => slope (T^[k] n)*intercept206 k n+offset206 (T^[k] n)*5^k

theorem coeff_exponent206 (k n : ℕ) : coeff k n=3^exponent206 k n := by
  induction k with
  | zero=>simp [coeff,exponent206]
  | succ k ih =>
    rw [coeff_last,ih,(step_data206 (T^[k] n)).1,exponent206,pow_add]

theorem budget_exponent206 (k n : ℕ) :
    budget206 k n+37*exponent206 k n ≤ 82*k := by
  induction k with
  | zero => simp [budget206,exponent206]
  | succ k ih =>
    rw [budget206,exponent206]
    have H := (step_data206 (T^[k] n)).2.2.2.2
    omega

/-- Exact affine intercept, including all additive terms. -/
theorem affine_exact206 (k n : ℕ) :
    5^k*T^[k] n=coeff k n*n+intercept206 k n := by
  induction k with
  | zero=>simp [coeff,intercept206]
  | succ k ih =>
    rw [pow_succ,Function.iterate_succ_apply',coeff_last,intercept206]
    have H := congrArg (fun z:ℕ=>5^k*z) (exact_step206 (T^[k] n))
    have J := congrArg (fun z:ℕ=>slope (T^[k] n)*z) ih
    nlinarith only[H,J]

/-- Provided the previous slope has not fallen below half the modulus,
the next intercept costs at most the exact branch charge. -/
private theorem intercept_step206 (k n : ℕ)
    (hI : intercept206 k n ≤ budget206 k n*coeff k n)
    (hS : 5^k ≤ 2*coeff k n) :
    intercept206 (k+1) n ≤ budget206 (k+1) n*coeff (k+1) n := by
  have H := Nat.mul_le_mul_left (slope (T^[k] n)) hI
  have J := Nat.mul_le_mul_left (offset206 (T^[k] n)) hS
  have M := (step_data206 (T^[k] n)).2.2.2.1
  have K := Nat.mul_le_mul_right (coeff k n) M
  rw [intercept206,budget206,coeff_last]
  nlinarith only[H,J,K]

private theorem slope_from_budget206 (k n : ℕ)
    (hI : intercept206 k n ≤ budget206 k n*coeff k n)
    (hB : budget206 k n < n) (hNo : n ≤ T^[k] n) :
    5^k < 2*coeff k n := by
  have hA : 0 < coeff k n := by rw [coeff_exponent206];positivity
  have E := affine_exact206 k n
  have J := Nat.mul_le_mul_left (5^k) hNo
  have K := Nat.mul_lt_mul_of_pos_left (show n+budget206 k n < 2*n by omega) hA
  have L : 5^k*n < (2*coeff k n)*n := by nlinarith only[E,J,K,hI]
  exact Nat.lt_of_mul_lt_mul_right L

/-- Adaptive finite-prefix bound: only the accumulated charge has to
stay below the start. In particular every start above 82k obeys the
strict half-slope threshold if its entire first k steps avoid descent. -/
theorem adaptive_budget206 (k n : ℕ)
    (hB : budget206 k n < n)
    (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    intercept206 k n ≤ budget206 k n*coeff k n ∧ 5^k < 2*coeff k n := by
  induction k with
  | zero => simp [intercept206,budget206,coeff]
  | succ k ih =>
    have hB' : budget206 k n < n := by rw [budget206] at hB;omega
    obtain ⟨hI,hS⟩ := ih hB' (fun j hj => hNo j (by omega))
    have hI' := intercept_step206 k n hI hS.le
    exact ⟨hI',slope_from_budget206 (k+1) n hI' hB (hNo _ le_rfl)⟩

/-- The slope threshold implies a high cumulative exponent. The
integer certificate 3^16 < 5^11 and 2^11 < 3^7 avoids real logarithms. -/
theorem exponent_lower206 (k n : ℕ) (hS : 5^k ≤ 2*coeff k n) :
    16*k ≤ 11*exponent206 k n+6 := by
  have h1 : (3:ℕ)^(16*k) ≤ (5:ℕ)^(11*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^16 ≤ 5^11) k
  have h2 := Nat.pow_le_pow_left hS 11
  rw [coeff_exponent206,mul_pow,←pow_mul,←pow_mul] at h2
  rw [Nat.mul_comm k 11,Nat.mul_comm (exponent206 k n) 11] at h2
  have h3 : 2^11*3^(11*exponent206 k n) < 3^(11*exponent206 k n+7) := by
    rw [pow_add,mul_comm (3^(11*exponent206 k n)) (3^7)]
    exact Nat.mul_lt_mul_of_pos_right (by decide : (2:ℕ)^11 < 3^7) (by positivity)
  have he : (3:ℕ)^(16*k) < 3^(11*exponent206 k n+7) := h1.trans_lt (h2.trans_lt h3)
  have H : 16*k < 11*exponent206 k n+7 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (3:ℕ))).mp he
  omega

/-- The high-exponent trajectory necessarily spends much less than
the worst-case branch budget: at most 29k+21. -/
theorem budget_from_slope206 (k n : ℕ) (hS : 5^k ≤ 2*coeff k n) :
    budget206 k n ≤ 29*k+21 := by
  have H := budget_exponent206 k n
  have J := exponent_lower206 k n hS
  omega

/-- A linear, rather than exponential, size threshold. If all of the
first k images stay at least n and n>29k+74, the exact intercept is
bounded by its adaptive budget and the strict slope test must hold. -/
theorem linear_prefix206 (k n : ℕ) (hn : 29*k+74 < n)
    (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    intercept206 k n ≤ budget206 k n*coeff k n ∧
    5^k < 2*coeff k n ∧ budget206 k n ≤ 29*k+21 := by
  induction k with
  | zero => simp [intercept206,budget206,coeff]
  | succ k ih =>
    obtain ⟨hI,hS,hB⟩ := ih (by omega) (fun j hj => hNo j (by omega))
    have hStep := (step_data206 (T^[k] n)).2.2.1
    have hB' : budget206 (k+1) n < n := by rw [budget206];omega
    have hI' := intercept_step206 k n hI hS.le
    have hS' := slope_from_budget206 (k+1) n hI' hB' (hNo _ le_rfl)
    exact ⟨hI',hS',budget_from_slope206 _ _ hS'.le⟩

/-- All prefix slope tests simultaneously under the same linear cutoff. -/
theorem all_prefix_slopes206 (k n : ℕ) (hn : 29*k+74 < n)
    (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    ∀ j ≤ k, 5^j < 2*coeff j n ∧ budget206 j n ≤ 29*j+21 := by
  intro j hj
  obtain ⟨_,hS,hB⟩ := linear_prefix206 j n (by omega) (fun i hi=>hNo i (hi.trans hj))
  exact ⟨hS,hB⟩

/-- The budget estimate yields a sharper integer ratio than the
half-slope test: the entire accumulated offset appears on the right. -/
theorem adaptive_ratio206 (k n : ℕ) (hB : budget206 k n < n)
    (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    5^k*n ≤ coeff k n*(n+budget206 k n) := by
  obtain ⟨hI,_⟩ := adaptive_budget206 k n hB hNo
  have E := affine_exact206 k n
  have H := Nat.mul_le_mul_left (5^k) (hNo k le_rfl)
  nlinarith only[E,H,hI]

/-- Every failed budget ratio yields a strict return in the observed
prefix, rather than merely an eventual unspecified descent. -/
theorem adaptive_ratio_descent206 (k n : ℕ) (hB : budget206 k n < n)
    (hFail : coeff k n*(n+budget206 k n) < 5^k*n) :
    ∃ j ≤ k, T^[j] n < n := by
  by_contra! h
  exact hFail.not_ge (adaptive_ratio206 k n hB h)

theorem linear_ratio206 (k n : ℕ) (hn : 29*k+74 < n)
    (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    5^k*n ≤ coeff k n*(n+29*k+21) := by
  obtain ⟨hI,_,hB⟩ := linear_prefix206 k n hn hNo
  have E := affine_exact206 k n
  have H := Nat.mul_le_mul_left (5^k) (hNo k le_rfl)
  have J := Nat.mul_le_mul_right (coeff k n) hB
  nlinarith only[E,H,hI,J]

theorem linear_ratio_descent206 (k n : ℕ) (hn : 29*k+74 < n)
    (hFail : coeff k n*(n+29*k+21) < 5^k*n) :
    ∃ j ≤ k, T^[j] n < n := by
  by_contra! h
  exact hFail.not_ge (linear_ratio206 k n hn h)

private def LinearSlope206 (n : ℕ) : Prop :=
  ∀ k : ℕ, 29*k+74 < n →
    5^k < 2*coeff k n ∧ 5^k*n ≤ coeff k n*(n+29*k+21)

private def AdaptiveSlope206 (n : ℕ) : Prop :=
  ∀ k : ℕ, budget206 k n < n →
    5^k < 2*coeff k n ∧ 5^k*n ≤ coeff k n*(n+budget206 k n)

theorem no_descent_linear206 (n : ℕ) (h : ∀ k : ℕ, n ≤ T^[k] n) :
    LinearSlope206 n := by
  intro k hk
  exact ⟨(linear_prefix206 k n hk (fun i _=>h i)).2.1,linear_ratio206 k n hk (fun i _=>h i)⟩

theorem no_descent_adaptive206 (n : ℕ) (h : ∀ k : ℕ, n ≤ T^[k] n) :
    AdaptiveSlope206 n := by
  intro k hk
  exact ⟨(adaptive_budget206 k n hk (fun i _=>h i)).2,adaptive_ratio206 k n hk (fun i _=>h i)⟩

/-- Above 74, the linear screen can be checked over exactly the
bounded index interval 0..floor((n-75)/29). -/
theorem linear_screen_finite206 (n : ℕ) (hn : 75 ≤ n) :
    LinearSlope206 n ↔ ∀ k ≤ (n-75)/29,
      5^k < 2*coeff k n ∧ 5^k*n ≤ coeff k n*(n+29*k+21) := by
  constructor
  · intro h k hk
    have H := (Nat.le_div_iff_mul_le (by decide : 0 < 29)).mp hk
    exact h k (by omega)
  · intro h k hk
    apply h k
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 29)).mpr (by omega)

/-- Generic counting bound with the new linear cutoff, applicable to
the finite first-descent set and the global never-descending candidates. -/
theorem linear_filter206 (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n : ℕ, P n → 29*k+74 < n → 5^k ≤ 2*coeff k n) :
    5^k * ((Finset.range (5^k)).filter P).card ≤ 5^k*(29*k+75)+2*17^k := by
  let U := Finset.range (5^k)
  let B := U.filter P
  let L := B.filter (fun n => 29*k+74 < n)
  let S := B.filter (fun n => ¬29*k+74 < n)
  have hSL : S.card ≤ 29*k+75 := by
    calc
      S.card ≤ (Finset.range (29*k+75)).card := by
        apply Finset.card_le_card
        intro n hn
        exact Finset.mem_range.mpr (by have H := (Finset.mem_filter.mp hn).2;omega)
      _ = _ := Finset.card_range _
  have hL : 5^k*L.card ≤ 2*17^k := by
    have hSub : L⊆U := fun n hn=>(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = ∑ n ∈ L, 5^k := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ L, 2*coeff k n := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := (Finset.mem_filter.mp hn).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        exact hP n h2 h1
      _ ≤ ∑ n ∈ U, 2*coeff k n :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (by intro n hn hnot;exact Nat.zero_le _)
      _ = _ := by rw [←Finset.mul_sum];dsimp [U];rw [sum_coeff]
  have hSplit := Finset.card_filter_add_card_filter_not (s:=B) (fun n=>29*k+74<n)
  change L.card+S.card=B.card at hSplit
  change 5^k*B.card≤_
  have hS := Nat.mul_le_mul_left (5^k) hSL
  nlinarith only[hL,hS,congrArg (fun x:ℕ=>5^k*x) hSplit]

open Classical in
private noncomputable def prefixBadCount206 (k : ℕ) : ℕ :=
  ((Finset.range (5^k)).filter (fun n=>∀ j≤k,n≤T^[j] n)).card

/-- A power-saving bound for actual finite stopping times with a linear
additive term, uniform at every depth. -/
theorem prefix_bad_count206 (k : ℕ) :
    5^k*prefixBadCount206 k ≤ 5^k*(29*k+75)+2*17^k := by
  classical
  exact linear_filter206 k (fun n=>∀ j≤k,n≤T^[j] n)
    (fun n h hn=>(linear_prefix206 k n hn h).2.1.le)


/-- A positive return has strictly negative multiplicative drift:
the exact coefficient is a power of three and cannot equal a
positive power of five. -/
theorem period_coeff_lt219 {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hRet : T^[k] n=n) : coeff k n < 5^k := by
  have E := affine_exact206 k n
  rw [hRet] at E
  have hL : coeff k n*n ≤ 5^k*n := by omega
  have hC : coeff k n ≤ 5^k := Nat.le_of_mul_le_mul_right hL hn
  by_contra! h
  have he : coeff k n=5^k := by omega
  have h5 : 5∣5^k := dvd_pow_self 5 hk.ne'
  exact coeff_not_dvd k n (he.symm ▸ h5)

/-- Exact upper coefficient for any positive k-periodic point. -/
private def maxCycleCoeff219 (k : ℕ) : ℕ := 3^(Nat.log 3 (5^k-1))

theorem cycle_coeff_bound219 {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hRet : T^[k] n=n) : coeff k n ≤ maxCycleCoeff219 k := by
  have H := period_coeff_lt219 hk hn hRet
  have hm : 5^k-1 ≠ 0 := by
    have H5 : 5 ≤ 5^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) (show 1 ≤ k by omega)
    omega
  rw [coeff_exponent206] at H ⊢
  have hE := (Nat.le_log_iff_pow_le (by decide : 1 < (3:ℕ)) hm).2
    (show 3^exponent206 k n ≤ 5^k-1 by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hE

/-- All minima of cycles with a period k satisfy a finite bound:
either they are already below the linear cutoff, or the positive
difference of the period modulus and coefficient pays the entire
linear intercept. -/
theorem minimum_cycle_bound219 {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hRet : T^[k] n=n) (hNo : ∀ j ≤ k, n ≤ T^[j] n) :
    n ≤ 29*k+74 ∨ (5^k-coeff k n)*n ≤ coeff k n*(29*k+21) := by
  by_cases H : n ≤ 29*k+74
  · exact Or.inl H
  · right
    have hC := period_coeff_lt219 hk hn hRet
    have I := linear_ratio206 k n (by omega) hNo
    have E : (5^k-coeff k n)*n+coeff k n*n=5^k*n := by
      rw [←Nat.add_mul,Nat.sub_add_cancel hC.le]
    have J : coeff k n*(n+29*k+21)=coeff k n*n+coeff k n*(29*k+21) := by ring
    rw [J] at I
    omega

/- Checked finite rational gap bound for periods 1 through 156.
The first harder exponent approximation occurs at period 157. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem period_gap_table219 : ∀ k : Fin 157, 0 < k.val →
    maxCycleCoeff219 k.val*(29*k.val+21) <
      (5^k.val-maxCycleCoeff219 k.val)*432118 := by decide

theorem short_minimum_bound219 {k n : ℕ} (hk : 0 < k) (hle : k ≤ 156) (hn : 0 < n)
    (hRet : T^[k] n=n) (hNo : ∀ j ≤ k,n ≤ T^[j] n) : n ≤ 432117 := by
  rcases minimum_cycle_bound219 hk hn hRet hNo with h|h
  · omega
  have hA := cycle_coeff_bound219 hk hn hRet
  have hGap := period_gap_table219 ⟨k,by omega⟩ hk
  change maxCycleCoeff219 k*(29*k+21) < (5^k-maxCycleCoeff219 k)*432118 at hGap
  by_contra! H
  have hL : coeff k n*(29*k+21) ≤ maxCycleCoeff219 k*(29*k+21) :=
    Nat.mul_le_mul_right _ hA
  have hGap' : 5^k-maxCycleCoeff219 k ≤ 5^k-coeff k n := Nat.sub_le_sub_left hA _
  have hR : (5^k-maxCycleCoeff219 k)*432118 ≤ (5^k-coeff k n)*n :=
    Nat.mul_le_mul hGap' (by omega)
  omega


private def openList219 : List ℕ := [51,301,551,131,256,506,86,111,136,211,336,361,386,461,486,511,586]

private theorem openList_eq219 (r : ℕ) : OpenResidue r ↔ r∈openList219 := by
  simp [OpenResidue,openList219]

private def shortDescentTest219 (q : ℕ) : Bool :=
  openList219.all (fun r => (List.range 26).any (fun j=>decide (T^[j] (625*q+r)<625*q+r)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_0219 : ∀ j : Fin 32, shortDescentTest219 (0+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_1219 : ∀ j : Fin 32, shortDescentTest219 (32+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_2219 : ∀ j : Fin 32, shortDescentTest219 (64+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_3219 : ∀ j : Fin 32, shortDescentTest219 (96+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_4219 : ∀ j : Fin 32, shortDescentTest219 (128+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_5219 : ∀ j : Fin 32, shortDescentTest219 (160+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_6219 : ∀ j : Fin 32, shortDescentTest219 (192+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_7219 : ∀ j : Fin 32, shortDescentTest219 (224+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_8219 : ∀ j : Fin 32, shortDescentTest219 (256+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_9219 : ∀ j : Fin 32, shortDescentTest219 (288+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_10219 : ∀ j : Fin 32, shortDescentTest219 (320+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_11219 : ∀ j : Fin 32, shortDescentTest219 (352+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_12219 : ∀ j : Fin 32, shortDescentTest219 (384+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_13219 : ∀ j : Fin 32, shortDescentTest219 (416+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_14219 : ∀ j : Fin 32, shortDescentTest219 (448+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_15219 : ∀ j : Fin 32, shortDescentTest219 (480+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_16219 : ∀ j : Fin 32, shortDescentTest219 (512+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_17219 : ∀ j : Fin 32, shortDescentTest219 (544+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_18219 : ∀ j : Fin 32, shortDescentTest219 (576+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_19219 : ∀ j : Fin 32, shortDescentTest219 (608+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_20219 : ∀ j : Fin 32, shortDescentTest219 (640+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem short_block_21219 : ∀ j : Fin 32, shortDescentTest219 (672+j.val)=true := by decide

private theorem short_test219 (q : ℕ) (hq : q < 704) : shortDescentTest219 q=true := by
  let i:=q%32
  let j:=q/32
  have hi : i<32 := Nat.mod_lt _ (by decide)
  have hj : j < 22 := by dsimp [j];omega
  have hq' : q=32*j+i := by dsimp [i,j];omega
  rw [hq']
  interval_cases j
  · exact short_block_0219 ⟨i,hi⟩
  · exact short_block_1219 ⟨i,hi⟩
  · exact short_block_2219 ⟨i,hi⟩
  · exact short_block_3219 ⟨i,hi⟩
  · exact short_block_4219 ⟨i,hi⟩
  · exact short_block_5219 ⟨i,hi⟩
  · exact short_block_6219 ⟨i,hi⟩
  · exact short_block_7219 ⟨i,hi⟩
  · exact short_block_8219 ⟨i,hi⟩
  · exact short_block_9219 ⟨i,hi⟩
  · exact short_block_10219 ⟨i,hi⟩
  · exact short_block_11219 ⟨i,hi⟩
  · exact short_block_12219 ⟨i,hi⟩
  · exact short_block_13219 ⟨i,hi⟩
  · exact short_block_14219 ⟨i,hi⟩
  · exact short_block_15219 ⟨i,hi⟩
  · exact short_block_16219 ⟨i,hi⟩
  · exact short_block_17219 ⟨i,hi⟩
  · exact short_block_18219 ⟨i,hi⟩
  · exact short_block_19219 ⟨i,hi⟩
  · exact short_block_20219 ⟨i,hi⟩
  · exact short_block_21219 ⟨i,hi⟩

/-- Every residual candidate below the period cutoff has a strict
descent within 25 steps. The other classes use the existing
four-step affine descent. -/
theorem small_cycle_descent219 (n:ℕ) (hn:40 < n) (hN:n≤432117) :
    ∃ k : ℕ,T^[k] n<n := by
  by_cases hR : OpenResidue (n%625)
  · let q:=n/625
    let r:=n%625
    have hq : q < 704 := by dsimp [q];omega
    have hN' : n=625*q+r := by dsimp [q,r];omega
    have hList : r∈openList219 := (openList_eq219 _).mp hR
    have H := List.all_eq_true.mp (short_test219 q hq) r hList
    obtain ⟨j,hj,hJ⟩:=List.any_eq_true.mp H
    exact ⟨j, by rw [hN']; exact of_decide_eq_true hJ⟩
  · exact residue_descent n hn hR

/-- Every positive point returning within 156 steps enters the
designated cycle. Unlike a finite search of starting values, this
excludes all competing cycles of these periods globally. -/
theorem short_cycle_hits219 (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hle : k ≤ 156) (hRet : T^[k] n=n) : ∃ j : ℕ,T^[j] n=2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n≤40
    · exact small_hits n hn hsmall
    · have hD : ∃ j : ℕ,T^[j] n<n := by
        by_contra! H
        obtain ⟨j,hj⟩ := small_cycle_descent219 n (by omega)
          (short_minimum_bound219 hk hle hn hRet (fun i _=>H i))
        exact (H j).not_gt hj
      obtain ⟨j,hj⟩:=hD
      have hR' : T^[k] (T^[j] n)=T^[j] n := by
        rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,hRet]
      obtain ⟨l,hl⟩ := ih (T^[j] n) hj (iterate_pos j n hn) hR'
      exact ⟨l+j,by rw [Function.iterate_add_apply,hl]⟩

private def NoShortCycle219 (n:ℕ) : Prop :=
  ∀ k : ℕ,0 < k → k≤156 → T^[k] n≠n

theorem no_descent_no_short_cycle219 (n:ℕ) (hn:40 < n) (h:∀ k:ℕ,n≤T^[k] n) :
    NoShortCycle219 n := by
  intro k hk hle hRet
  have H:=short_minimum_bound219 hk hle (by omega) hRet (fun i _=>h i)
  obtain ⟨j,hj⟩:=small_cycle_descent219 n hn H
  exact (h j).not_gt hj



/-- Affine coalescence is stronger than forward descent. Whenever
two residue cylinders have aligned affine iterates and the second
has a smaller starting point and smaller stride, every member of
the first cylinder coalesces with a strictly smaller positive
start, even at arbitrarily large values of q. -/
theorem affine_coalescence_family223 (k j n y C D q : ℕ)
    (hy : 0 < y) (hyn : y < n) (hStride : 5^j*D < 5^k*C)
    (hMeet : T^[k] n=T^[j] y) (hCoeff : coeff k n*C=coeff j y*D) :
    0 < y+5^j*D*q ∧ y+5^j*D*q < n+5^k*C*q ∧
      T^[k] (n+5^k*C*q)=T^[j] (y+5^j*D*q) := by
  refine ⟨by omega,?_ ,?_⟩
  · have H := Nat.mul_le_mul_right q hStride.le
    omega
  · rw [mul_assoc (5^k) C q,mul_assoc (5^j) D q,
      (affine_cylinder k n (C*q)).1,(affine_cylinder j y (D*q)).1,hMeet,
      ←mul_assoc (coeff k n) C q,hCoeff,mul_assoc]

/-- A finite certificate row: residue, two iterate lengths,
smaller base point, and the scaled quotient stride. -/
private def CoalRow223 := ℕ × ℕ × ℕ × ℕ × ℕ

private def coalRows223 : List CoalRow223 :=
[
  (86,4,3,51,81),
  (386,1,2,211,375),
  (711,4,3,426,81),
  (736,1,3,676,125),
  (836,1,2,461,375),
  (881,1,2,486,375),
  (926,1,2,511,375),
  (961,1,3,881,125),
  (1176,3,5,1086,5),
  (1336,4,3,801,81),
  (1636,1,3,1506,125),
  (1736,1,2,961,375),
  (1961,1,2,1086,375),
  (2006,1,2,1111,375),
  (2086,1,3,1926,125),
  (2176,1,3,2006,125),
  (2586,4,3,1551,81),
  (2636,1,2,1461,375),
  (2861,1,2,1586,375),
  (2986,1,3,2756,125),
  (3086,1,2,1711,375),
  (3176,1,2,1761,375),
  (3211,4,3,1926,81),
  (3256,1,3,3006,125),
  (3836,4,3,2301,81),
  (4006,2,4,3711,25),
  (4111,1,3,3801,125),
  (4211,1,2,2336,375),
  (4256,1,2,2361,375),
  (4301,1,2,2386,375),
  (4336,1,3,4006,125),
  (4461,4,3,2676,81),
  (4886,1,2,2711,375),
  (5086,4,3,3051,81),
  (5111,1,2,2836,375),
  (5336,1,2,2961,375),
  (5461,1,3,5051,125),
  (5551,1,3,5131,125),
  (5711,4,3,3426,81),
  (6011,1,2,3336,375),
  (6136,1,3,5676,125),
  (6211,4,6,5736,1),
  (6336,4,3,3801,81),
  (6361,1,3,5881,125),
  (6461,1,2,3586,375),
  (6506,1,2,3611,375),
  (6551,1,2,3636,375),
  (6961,4,3,4176,81),
  (7361,1,2,4086,375),
  (7381,2,4,6836,25),
  (7586,1,2,4211,375),
  (7631,1,2,4236,375),
  (7711,1,3,7131,125),
  (7756,1,3,7176,125),
  (8211,4,3,4926,81),
  (8261,1,2,4586,375),
  (8486,1,2,4711,375),
  (8711,1,2,4836,375),
  (8801,1,2,4886,375),
  (8836,4,3,5301,81),
  (9461,4,3,5676,81),
  (9511,1,3,8801,125),
  (9736,1,3,9006,125),
  (9836,1,2,5461,375),
  (9881,1,2,5486,375),
  (9926,1,2,5511,375),
  (10051,1,3,9301,125),
  (10086,4,3,6051,81),
  (10511,1,2,5836,375),
  (10711,4,3,6426,81),
  (10736,1,2,5961,375),
  (10756,2,4,9961,25),
  (10961,1,2,6086,375),
  (11086,1,3,10256,125),
  (11131,1,3,10301,125),
  (11301,3,5,10461,5),
  (11336,4,3,6801,81),
  (11636,1,2,6461,375),
  (11761,1,3,10881,125),
  (11961,4,3,7176,81),
  (12086,1,2,6711,375),
  (12131,1,2,6736,375),
  (12176,1,2,6761,375),
  (12211,1,3,11301,125),
  (12586,4,3,7551,81),
  (12886,1,3,11926,125),
  (12986,1,2,7211,375),
  (13051,4,6,12086,1),
  (13211,1,2,7336,375),
  (13256,1,2,7361,375),
  (13381,1,3,12381,125),
  (13426,1,3,12426,125),
  (13836,4,3,8301,81),
  (13886,1,2,7711,375),
  (14111,1,2,7836,375),
  (14236,1,3,13176,125),
  (14336,1,2,7961,375),
  (14426,1,2,8011,375),
  (14461,4,3,8676,81),
  (14506,1,3,13426,125),
  (14676,3,5,13586,5),
  (15086,4,3,9051,81),
  (15136,1,3,14006,125),
  (15461,1,2,8586,375),
  (15506,1,2,8611,375),
  (15551,1,2,8636,375),
  (15586,1,3,14426,125),
  (15676,1,3,14506,125),
  (15711,4,3,9426,81),
  (16136,1,2,8961,375),
  (16336,4,3,9801,81),
  (16361,1,2,9086,375),
  (16586,1,2,9211,375),
  (16756,1,3,15506,125),
  (16801,1,3,15551,125)
]

private def rowValid223 : CoalRow223 → Prop
  | (r,k,j,y,D) =>
    r < 16875 ∧ 0 < y ∧ y < r ∧ k ≤ 4 ∧
      5^j*D < 16875 ∧ T^[k] r=T^[j] y ∧
      coeff k r*(27*5^(4-k))=coeff j y*D

private instance (row : CoalRow223) : Decidable (rowValid223 row) := by
  rcases row with ⟨r,k,j,y,D⟩
  unfold rowValid223
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coalRows_valid223 : coalRows223.all (fun r=>decide (rowValid223 r))=true := by
  decide

private theorem row_sound223 (row : CoalRow223) (h : row∈coalRows223) : rowValid223 row := by
  exact of_decide_eq_true (List.all_eq_true.mp coalRows_valid223 row h)

private def coalResidues223 : List ℕ := coalRows223.map Prod.fst

private theorem coalRows_count223 : coalResidues223.length=115 ∧ coalResidues223.Nodup := by
  decide

private def refinedOpen223 : List ℕ :=
  openList219.flatMap (fun r=>(List.range 27).map (fun q=>r+625*q))

private def remainingResidues223 : List ℕ :=
  refinedOpen223.filter (fun r=> !coalResidues223.contains r)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem refined_counts223 :
    refinedOpen223.length=459 ∧ refinedOpen223.Nodup ∧
    remainingResidues223.length=344 ∧ remainingResidues223.Nodup := by decide

private def certifiedResidue223 (n : ℕ) : Prop := n%16875 ∈ coalResidues223

private instance (n : ℕ) : Decidable (certifiedResidue223 n) := by
  unfold certifiedResidue223
  infer_instance

private theorem lift_row223 (row : CoalRow223) (hValid : rowValid223 row) (q : ℕ) :
    ∃ y k j : ℕ, 0 < y ∧ y < row.1+16875*q ∧
      T^[k] (row.1+16875*q)=T^[j] y := by
  rcases row with ⟨r,k,j,y,D⟩
  obtain ⟨hr,hy,hyr,hk,hS,hMeet,hCoeff⟩:=hValid
  change ∃ t k j : ℕ, 0 < t ∧ t < r+16875*q ∧ T^[k] (r+16875*q)=T^[j] t
  have E : 5^k*(27*5^(4-k))=16875 := by
    calc
      _=27*(5^k*5^(4-k)):=by ring
      _=27*5^(k+(4-k)):=by rw [pow_add]
      _=16875:=by rw [show k+(4-k)=4 by omega];decide
  have hStride : 5^j*D < 5^k*(27*5^(4-k)) := by rwa [E]
  have H := affine_coalescence_family223 k j r y (27*5^(4-k)) D q hy hyr hStride hMeet hCoeff
  rw [E] at H
  exact ⟨y+5^j*D*q,k,j,H⟩

/-- Each of the 115 classes modulo 16875 contains no least positive
counterexample, using exact coalescence rather than forward
stopping-time descent. -/
theorem certified_coalescence223 (n : ℕ) (h : certifiedResidue223 n) :
    ∃ y k j : ℕ, 0 < y ∧ y < n ∧ T^[k] n=T^[j] y := by
  unfold certifiedResidue223 coalResidues223 at h
  obtain ⟨row,hRow,hEq⟩:=List.mem_map.mp h
  have hV := row_sound223 row hRow
  obtain ⟨y,k,j,hy,hyn,hM⟩:=lift_row223 row hV (n/16875)
  change row.1=n%16875 at hEq
  have E : row.1+16875*(n/16875)=n := by rw [hEq];omega
  rw [E] at hyn hM
  exact ⟨y,k,j,hy,hyn,hM⟩

private theorem residue86_table223 : ∀ t : Fin 27, 86+625*t.val ∈ coalResidues223 := by
  decide

/-- All 27 lifts of the original residue 86 are covered, hence this
entire infinite residue class can be removed from R1's residual
list. -/
theorem residue86_certified223 (n : ℕ) (h : n%625=86) :
    certifiedResidue223 n := by
  unfold certifiedResidue223
  let r:=n%16875
  let t:=r/625
  have hr : r < 16875 := Nat.mod_lt _ (by decide)
  have ht : t < 27 := by dsimp [t];omega
  have E : r%625=86 := by dsimp [r];omega
  have F : r=86+625*t := by dsimp [t];omega
  change r∈coalResidues223
  rw [F]
  exact residue86_table223 ⟨t,ht⟩

private theorem cycle_three223 : T^[3] 2=2 := by decide

private theorem cycle_repeat223 (j : ℕ) : T^[3*j] 2=2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3*(j+1)=3+3*j by omega,Function.iterate_add_apply,ih,cycle_three223]

/-- Eventual entry is invariant under asynchronous coalescence:
the smaller start may have already entered the designated 3-cycle
before the two trajectories meet. -/
theorem hits_transfer223 (n y k j : ℕ)
    (hMeet : T^[k] n=T^[j] y) (hY : ∃ t : ℕ,T^[t] y=2) :
    ∃ t : ℕ,T^[t] n=2 := by
  obtain ⟨t,ht⟩:=hY
  have E : T^[3*j+t] y=2 := by rw [Function.iterate_add_apply,ht,cycle_repeat223]
  refine ⟨(2*j+t)+k,?_⟩
  rw [Function.iterate_add_apply,hMeet,←Function.iterate_add_apply,
    show (2*j+t)+j=3*j+t by omega]
  exact E

private def CoalescenceBarrier223 (n : ℕ) : Prop :=
  ∀ y k j : ℕ,0 < y → y < n → T^[k] n≠T^[j] y


/-- A reverse residue certificate is independently checkable:
the displayed ancestor has smaller intercept and smaller stride.
There is no bound on the lifted target. -/
private def ReverseRow228 := ℕ × ℕ × ℕ × ℕ

private def reverseRows228 : List ReverseRow228 :=
[
  (2,8,1,1),
  (3,7,1,2),
  (3,16,6,2),
  (6,145,111,4),
  (6,172,136,4),
  (6,433,361,4),
  (6,460,386,4),
  (9,590,461,6),
  (9,1855,1461,6),
  (9,2170,1711,6),
  (9,3592,2836,6),
  (9,3740,2961,6),
  (9,4600,3636,6),
  (9,5356,4236,6),
  (9,6103,4836,6),
  (9,7525,5961,6),
  (9,8155,6461,6),
  (9,8533,6761,6),
  (9,9289,7361,6),
  (9,12088,9586,6),
  (9,12408,9836,6),
  (9,13825,10961,6),
  (9,14806,11736,6),
  (9,14833,11761,6),
  (9,15558,12336,6),
  (9,17605,13961,6),
  (9,17758,14086,6),
  (9,18739,14861,6),
  (9,18766,14886,6),
  (12,6670,4886,8),
  (12,7447,5461,8),
  (12,9824,7211,8),
  (12,10918,8011,8),
  (12,11693,8586,8),
  (12,25813,18961,8),
  (12,26839,19711,8),
  (12,30408,22336,8),
  (12,31087,22836,8),
  (12,32171,23636,8),
  (12,33031,24261,8),
  (12,33810,24836,8),
  (12,36019,26461,8),
  (12,40609,29836,8),
  (12,43237,31761,8),
  (12,45712,33586,8),
  (12,51706,37986,8),
  (12,52340,38461,8),
  (12,53200,39086,8),
  (12,60202,44236,8),
  (12,61939,45511,8),
  (12,62713,46086,8),
  (12,63406,46586,8),
  (12,81424,59836,8),
  (12,84826,62336,8),
  (12,86563,63611,8),
  (12,94172,69211,8),
  (12,96769,71111,8),
  (12,97574,71711,8),
  (12,111187,81711,8),
  (12,114589,84211,8),
  (12,115435,84836,8),
  (12,118837,87336,8),
  (12,125641,92336,8),
  (12,127000,93336,8),
  (12,130744,96086,8),
  (12,131248,96461,8),
  (12,136688,100461,8),
  (12,140090,102961,8),
  (12,153361,112711,8),
  (12,156252,114836,8),
  (12,166456,122336,8),
  (12,169858,124836,8),
  (12,182269,133961,8),
  (12,187750,137986,8),
  (12,189487,139261,8),
  (12,190261,139836,8),
  (12,191998,141111,8),
  (12,197983,145511,8),
  (12,198768,146086,8),
  (12,212032,155836,8),
  (12,214111,157361,8),
  (12,216285,158961,8),
  (12,218152,160336,8),
  (12,220027,161711,8),
  (12,224317,164861,8),
  (12,224344,164886,8),
  (12,234550,172386,8),
  (12,238393,175211,8),
  (12,243019,178611,8),
  (12,244513,179711,8),
  (12,245533,180461,8),
  (12,248599,182711,8),
  (12,253189,186086,8),
  (12,254719,187211,8),
  (12,258292,189836,8),
  (12,258801,190211,8),
  (12,262532,192961,8),
  (12,272782,200486,8),
  (12,277035,203611,8),
  (12,283795,208586,8),
  (12,294004,216086,8),
  (12,297406,218586,8),
  (12,299143,219861,8),
  (12,302500,222336,8),
  (12,305048,224211,8),
  (12,305902,224836,8),
  (12,309349,227361,8),
  (12,309817,227711,8),
  (12,319551,234861,8),
  (12,322565,237086,8),
  (12,325531,239261,8),
  (12,329779,242386,8),
  (12,339580,249586,8),
  (12,343828,252711,8),
  (12,345700,254086,8),
  (12,349948,257211,8),
  (12,351892,258636,8),
  (12,362098,266136,8),
  (12,365081,268336,8),
  (12,365941,268961,8),
  (12,370567,272361,8),
  (12,372061,273461,8),
  (12,377331,277336,8),
  (12,380800,279886,8),
  (12,382267,280961,8),
  (12,383315,281736,8),
  (12,394338,289836,8),
  (12,400330,294236,8),
  (12,400969,294711,8),
  (12,404578,297361,8),
  (12,410563,301761,8),
  (12,414816,304886,8),
  (12,425831,312986,8),
  (12,426691,313611,8),
  (12,430048,316086,8),
  (12,430732,316586,8),
  (12,433450,318586,8),
  (12,434296,319211,8),
  (12,434985,319711,8),
  (12,436854,321086,8),
  (12,436897,321111,8),
  (12,436924,321136,8),
  (12,437698,321711,8),
  (12,444502,326711,8),
  (12,447130,328636,8),
  (12,449605,330461,8),
  (12,455599,334861,8),
  (12,457093,335961,8),
  (12,457332,336136,8),
  (12,458113,336711,8),
  (12,467299,343461,8),
  (12,477501,350961,8),
  (12,483611,355461,8),
  (12,485317,356711,8),
  (12,488719,359211,8),
  (12,500618,367961,8),
  (12,508348,373636,8),
  (12,515080,378586,8),
  (12,518482,381086,8),
  (12,519333,381711,8),
  (12,521096,383011,8),
  (12,521881,383586,8),
  (12,522735,384211,8),
  (12,528517,388461,8),
  (12,530893,390211,8),
]

private def reverseValid228 : ReverseRow228 → Prop
  | (e,r,x,j) =>
    e≤12 ∧ 0<x ∧ x<r ∧ r<3^e ∧
    T^[j] x=r ∧ coeff j x=3^e ∧ 5^j<3^e

private instance (row : ReverseRow228) : Decidable (reverseValid228 row) := by
  rcases row with ⟨e,r,x,j⟩
  unfold reverseValid228
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem reverseRows_valid228 : reverseRows228.all (fun r=>decide (reverseValid228 r))=true := by
  decide

private theorem reverse_row_sound228 (row : ReverseRow228) (h : row∈reverseRows228) : reverseValid228 row := by
  exact of_decide_eq_true (List.all_eq_true.mp reverseRows_valid228 row h)

private def reverseDisjoint228 (a b : ReverseRow228) : Prop :=
  a.2.1 % (3^min a.1 b.1) ≠ b.2.1 % (3^min a.1 b.1)

private instance (a b : ReverseRow228) : Decidable (reverseDisjoint228 a b) := by
  unfold reverseDisjoint228
  infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- Different rows describe disjoint arithmetic progressions. A
row at exponent e occupies exactly 3^(12-e) residue classes modulo
3^12. The checked sum counts their union without expanding a table
of 531441 entries. -/
private theorem reverseRows_count228 :
    reverseRows228.length=165 ∧
    reverseRows228.Pairwise reverseDisjoint228 ∧
    (reverseRows228.map (fun row=>3^(12-row.1))).sum=102061 := by decide

/-- In a minimal counterexample, every matching reverse cylinder
at every forward iterate must begin at or above the original
starting value. This supplies an exact linear lower bound on
that iterate, stronger than mere non-descent. -/
theorem inverse_barrier228 (n k j x r c : ℕ)
    (hBarrier:CoalescenceBarrier223 n) (hx:0<x) (hc:0<c)
    (hT:T^[j] x=r) (hCoeff:coeff j x=c)
    (hMod:(T^[k] n)%c=r) :
    c*n+5^j*r≤5^j*(T^[k] n)+c*x := by
  let z:=T^[k] n
  let q:=z/c
  have hZ:z=r+c*q:=by
    have H:=Nat.mod_add_div z c
    change z%c=r at hMod
    rw[hMod] at H
    exact H.symm
  let y:=x+5^j*q
  have hy:0<y:=by dsimp[y];omega
  have hY:T^[j] y=z:=by
    change T^[j] (x+5^j*q)=z
    rw[(affine_cylinder j x q).1,hT,hCoeff,←hZ]
  have hN:n≤y:=by
    by_contra! h
    exact hBarrier y k j hy h hY.symm
  have hMul:=Nat.mul_le_mul_left c hN
  change c*n≤c*(x+5^j*q) at hMul
  change c*n+5^j*r≤5^j*z+c*x
  have hZmul:=congrArg (fun t:ℕ=>5^j*t) hZ
  nlinarith only[hMul,hZmul]

private def ReverseBarrier228 (n:ℕ) : Prop :=
  ∀ k (row:ReverseRow228),row∈reverseRows228 →
    (T^[k] n)%(3^row.1)=row.2.1 →
    (3^row.1)*n+(5^row.2.2.2)*row.2.1≤
      (5^row.2.2.2)*(T^[k] n)+(3^row.1)*row.2.2.1

theorem reverse_barrier228 (n:ℕ) (h:CoalescenceBarrier223 n) : ReverseBarrier228 n := by
  intro k row hRow hMod
  have H:=reverse_row_sound228 row hRow
  rcases row with ⟨e,r,x,j⟩
  obtain ⟨he,hx,_,_,hT,hC,_⟩:=H
  exact inverse_barrier228 n k j x r (3^e) h hx (by positivity) hT hC hMod

private def ReverseForbidden228 (n:ℕ) : Prop :=
  ∃ row∈reverseRows228,n%(3^row.1)=row.2.1

/-- Every target in any of the reverse residue classes has a
strictly smaller positive ancestor, not just for small targets. -/
theorem reverse_forbidden_coalescence228 (n:ℕ) (h:ReverseForbidden228 n):
    ∃ y j:ℕ,0<y ∧ y<n ∧ T^[j] y=n := by
  obtain ⟨row,hRow,hMod⟩:=h
  have H:=reverse_row_sound228 row hRow
  rcases row with ⟨e,r,x,j⟩
  obtain ⟨he,hx,hxr,hr,hT,hC,hStride⟩:=H
  let q:=n/(3^e)
  have hN:n=r+3^e*q:=by
    have H:=Nat.mod_add_div n (3^e)
    change n%(3^e)=r at hMod
    rw[hMod] at H
    exact H.symm
  refine ⟨x+5^j*q,j,by omega,?_,?_⟩
  · have H:=Nat.mul_le_mul_right q hStride.le
    omega
  · rw[(affine_cylinder j x q).1,hT,hC,←hN]

theorem barrier_avoids_reverse228 (n:ℕ) (h:CoalescenceBarrier223 n) : ¬ReverseForbidden228 n := by
  intro H
  obtain ⟨y,j,hy,hyn,hM⟩:=reverse_forbidden_coalescence228 n H
  exact h y 0 j hy hyn (by simpa using hM.symm)

/-- Construct a new coalescence certificate by matching the residue
of a forward iterate with a reverse cylinder. Divisibility of the
forward stride by the reverse coefficient makes the match hold
for the whole forward cylinder, with no further refinement. -/
theorem inverse_cylinder228 (k n C j x r c q:ℕ)
    (hx:0<x) (hc:0<c)
    (hT:T^[j] x=r) (hCoeff:coeff j x=c)
    (hMod:(T^[k] n)%c=r)
    (hDiv:c∣coeff k n*C)
    (hBase:x+5^j*((T^[k] n)/c)<n)
    (hStride:5^j*((coeff k n*C)/c)<5^k*C) :
    ∃ y:ℕ,0<y ∧ y<n+5^k*C*q ∧ T^[k] (n+5^k*C*q)=T^[j] y := by
  let z:=T^[k] n
  let t:=z/c
  let w:=x+5^j*t
  let D:=(coeff k n*C)/c
  have hz:z=r+c*t:=by
    have H:=Nat.mod_add_div z c
    change z%c=r at hMod
    rw[hMod] at H
    exact H.symm
  have hm:T^[j] w=z:=by
    change T^[j] (x+5^j*t)=z
    rw[(affine_cylinder j x t).1,hT,hCoeff,←hz]
  have hC:coeff j w=c:=by
    change coeff j (x+5^j*t)=c
    rw[(affine_cylinder j x t).2,hCoeff]
  have hCD:coeff k n*C=coeff j w*D:=by
    rw[hC]
    dsimp[D]
    exact (Nat.mul_div_cancel' hDiv).symm
  have H:=affine_coalescence_family223 k j n w C D q
    (by dsimp[w];omega) hBase hStride hm.symm hCD
  exact ⟨w+5^j*D*q,H⟩

private def pureRoots228 : List ℕ := [8176,13381,5836,10336,3611,11136]

private def pureValid228 (r:ℕ) : Prop :=
  r<15625 ∧ (T^[6] r)%9=8 ∧ 9∣coeff 6 r ∧
    1+5*((T^[6] r)/9)<r ∧ 5*((coeff 6 r)/9)<15625

private instance (r:ℕ) : Decidable (pureValid228 r) := by
  unfold pureValid228
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem pureRoots_valid228 : pureRoots228.all (fun r=>decide (pureValid228 r))=true := by decide

private def pureLift228 : List ℕ :=
  pureRoots228.flatMap (fun r=>(List.range 27).map (fun q=>r+15625*q))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- In the common refinement 27*5^6, precisely 130 of the six
pure classes' 162 lifts are new relative to the R223 certificates.
All six fall in the original R1 residual classes. -/
private theorem pureLift_count228 :
    (pureRoots228.all (fun r=>openList219.contains (r%625)))=true ∧
    pureLift228.length=162 ∧ pureLift228.Nodup ∧
    (pureLift228.filter (fun r=> !coalResidues223.contains (r%16875))).length=130 := by decide

private def PureForbidden228 (n:ℕ) : Prop := n%15625∈pureRoots228

/-- Six complete pure 5-adic classes at depth six coalesce by the
same reverse cylinder with ancestor 1, image 8 and coefficient 9.
No restriction on n modulo a power of three is needed. -/
theorem pure_forbidden_coalescence228 (n:ℕ) (h:PureForbidden228 n):
    ∃ y:ℕ,0<y ∧ y<n ∧ T^[6] n=T y := by
  let r:=n%15625
  let q:=n/15625
  have hR:r∈pureRoots228:=h
  have hRow: pureValid228 r:=of_decide_eq_true (List.all_eq_true.mp pureRoots_valid228 r hR)
  obtain ⟨hr,hMod,hDiv,hBase,hStride⟩:=hRow
  have H:=inverse_cylinder228 6 r 1 1 1 8 9 q
    (by decide) (by decide) (by decide) (by decide) hMod
    (by simpa using hDiv) (by simpa using hBase) (by norm_num;exact hStride)
  have E:r+5^6*1*q=n:=by
    norm_num
    change n%15625+15625*(n/15625)=n
    exact Nat.mod_add_div n 15625
  rw[E] at H
  obtain ⟨y,hy,hyn,hM⟩:=H
  exact ⟨y,hy,hyn,by simpa using hM⟩

theorem barrier_avoids_pure228 (n:ℕ) (h:CoalescenceBarrier223 n) : ¬PureForbidden228 n := by
  intro H
  obtain ⟨y,hy,hyn,hM⟩:=pure_forbidden_coalescence228 n H
  exact h y 6 1 hy hyn (by simpa using hM)



/-- Reverse accumulation pays the additive offset of each branch
using the coefficient of its *suffix*. When the endpoint is a
positive minimum of the path, a suffix never has coefficient above
its denominator. The slope-nine branch pays only 5/9 of its offset. -/
private def reverseCharge237 (n : ℕ) : ℕ :=
  (![0,35,58,22,82] : Fin 5 → ℕ) ⟨n%5,Nat.mod_lt n (by decide)⟩

private def reverseBudget237 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => reverseCharge237 n+reverseBudget237 k (T n)

private theorem exponent_head237 (k n : ℕ) :
    exponent206 (k+1) n=weight206 n+exponent206 k (T n) := by
  induction k generalizing n with
  | zero => simp [exponent206]
  | succ k ih =>
    rw [exponent206,ih,exponent206,Function.iterate_succ_apply]
    omega

private theorem reverse_charge_bound237 (n : ℕ) :
    reverseCharge237 n+23*weight206 n≤82 := by
  exact (show ∀ i:Fin 5,
      (![0,35,58,22,82] : Fin 5 → ℕ) i+
      23*(![0,2,1,1,0] : Fin 5 → ℕ) i≤82 by decide) ⟨n%5,Nat.mod_lt n (by decide)⟩

private theorem reverse_budget_bound237 (k n : ℕ) :
    reverseBudget237 k n+23*exponent206 k n≤82*k := by
  induction k generalizing n with
  | zero => simp [reverseBudget237,exponent206]
  | succ k ih =>
    rw [reverseBudget237,exponent_head237]
    have H:=reverse_charge_bound237 n
    have I:=ih (T n)
    omega

private theorem intercept_head237 (k n : ℕ) :
    intercept206 (k+1) n=coeff k (T n)*offset206 n+5*intercept206 k (T n) := by
  have E:=affine_exact206 (k+1) n
  have F:=affine_exact206 k (T n)
  have G:=exact_step206 n
  rw [Function.iterate_succ_apply,coeff,pow_succ] at E
  have H:=congrArg (fun t:ℕ=>5*t) F
  have J:=congrArg (fun t:ℕ=>coeff k (T n)*t) G
  nlinarith only[E,H,J]

private theorem reverse_charge_pay237 (n c M : ℕ) (hC:c≤M)
    (hS:slope n*c≤5*M) :
    2*offset206 n*c≤M*reverseCharge237 n := by
  let i:Fin 5:=⟨n%5,Nat.mod_lt n (by decide)⟩
  have H : ∀ i:Fin 5, ∀ c M:ℕ, c≤M → a i*c≤5*M →
      2*(![0,31,29,11,41] : Fin 5 → ℕ) i*c≤
      M*(![0,35,58,22,82] : Fin 5 → ℕ) i := by
    intro i c M hC hS
    fin_cases i <;> simp [a] at * <;> omega
  exact H i c M hC hS


/-- The suffix argument works with any positive floor of the path,
even if the endpoint is not minimal. The endpoint appears only as
a factor on the right, and cancels in the no-descent inequality. -/
theorem reverse_intercept_floor237 (k x m:ℕ) (_hm:0 < m)
    (hFloor:∀ j ≤ k,m ≤ T^[j] x) :
    10*intercept206 k x*m ≤ 5^k*T^[k] x*reverseBudget237 k x := by
  induction k generalizing x with
  | zero => simp [intercept206,reverseBudget237]
  | succ k ih =>
    have hTail:∀ j ≤ k,m ≤ T^[j] (T x):=by
      intro j hj
      simpa only[Function.iterate_succ_apply] using hFloor (j+1) (by omega)
    have hE:=ih (T x) hTail
    let z:=T^[k] (T x)
    have hmT:m ≤ T x:=by simpa using hTail 0 (Nat.zero_le k)
    have hmX:m ≤ x:=by simpa using hFloor 0 (Nat.zero_le (k+1))
    have F:=affine_exact206 k (T x)
    change 5^k*z=coeff k (T x)*T x+intercept206 k (T x) at F
    have hC:coeff k (T x)*m ≤ 5^k*z:=
      (Nat.mul_le_mul_left _ hmT).trans (by omega)
    have J:=affine_exact206 (k+1) x
    rw[Function.iterate_succ_apply,coeff,pow_succ] at J
    change 5^k*5*z=slope x*coeff k (T x)*x+intercept206 (k+1) x at J
    have hS:slope x*(coeff k (T x)*m) ≤ 5*(5^k*z):=by
      have U:=Nat.mul_le_mul_left (slope x*coeff k (T x)) hmX
      nlinarith only[U,J,Nat.zero_le (intercept206 (k+1) x)]
    have hPay:=reverse_charge_pay237 x (coeff k (T x)*m) (5^k*z) hC hS
    change 10*intercept206 k (T x)*m ≤ 5^k*z*reverseBudget237 k (T x) at hE
    rw[intercept_head237,reverseBudget237,pow_succ,Function.iterate_succ_apply]
    change 10*(coeff k (T x)*offset206 x+5*intercept206 k (T x))*m ≤ 
      5^k*5*z*(reverseCharge237 x+reverseBudget237 k (T x))
    calc
      _=5*(2*offset206 x*(coeff k (T x)*m)+10*intercept206 k (T x)*m):=by ring
      _ ≤ 5*(5^k*z*reverseCharge237 x+5^k*z*reverseBudget237 k (T x)):=
        Nat.mul_le_mul_left _ (Nat.add_le_add hPay hE)
      _= _:=by ring

/-- All no-descent prefixes, of arbitrary length, satisfy the sharp
reverse-budget slope bound. There is no assumption comparing the
prefix length or its charge to the initial value. -/
theorem prefix_reverse_gap237 (k n:ℕ) (hn:0 < n)
    (hNo:∀ j ≤ k,n ≤ T^[j] n) :
    10*(5^k-coeff k n)*n ≤ 5^k*(82*k-23*exponent206 k n) := by
  by_cases HC:5^k ≤ coeff k n
  · rw[Nat.sub_eq_zero_of_le HC];simp
  have I:=reverse_intercept_floor237 k n n hn hNo
  let z:=T^[k] n
  have hz:0 < z:=iterate_pos k n hn
  have hzN:n ≤ z:=hNo k le_rfl
  change 10*intercept206 k n*n ≤ 5^k*z*reverseBudget237 k n at I
  have E:=affine_exact206 k n
  change 5^k*z=coeff k n*n+intercept206 k n at E
  have Q:=congrArg (fun t:ℕ=>10*t*n) E
  have C:=Nat.mul_le_mul_left (10*coeff k n*n) hzN
  have H : (10*5^k*n)*z ≤ (10*coeff k n*n+5^k*reverseBudget237 k n)*z:=by
    nlinarith only[I,Q,C]
  have J:=Nat.le_of_mul_le_mul_right H hz
  have hB:=reverse_budget_bound237 k n
  have hEq: 5^k-coeff k n+coeff k n=5^k:=Nat.sub_add_cancel (by omega)
  have hEq': 10*(5^k-coeff k n)*n+10*coeff k n*n=10*5^k*n:=by
    nlinarith only[congrArg (fun t:ℕ=>10*t*n) hEq]
  have hK:=Nat.mul_le_mul_left (5^k) (show reverseBudget237 k n ≤ 82*k-23*exponent206 k n by omega)
  omega

private def ReverseSlope237 (n:ℕ) : Prop :=
  ∀ k:ℕ,10*(5^k-coeff k n)*n ≤ 5^k*(82*k-23*exponent206 k n)

theorem no_descent_reverse_slope237 (n:ℕ) (hn:0 < n)
    (hNo:∀ j:ℕ,n ≤ T^[j] n) : ReverseSlope237 n :=
  fun k=>prefix_reverse_gap237 k n hn (fun i _=>hNo i)


/-- The forward half-slope test now needs only n>10k+10 rather than
n>29k+74. A first failed prefix would have accumulated too much
reverse charge for the exponent already attained one step earlier. -/
theorem reverse_linear237 (k n:ℕ) (hn:10*k+10 < n)
    (hNo:∀ j ≤ k,n ≤ T^[j] n) : 5^k < 2*coeff k n := by
  induction k with
  | zero => simp[coeff]
  | succ k ih =>
    have hPrev:=ih (by omega) (fun j hj=>hNo j (by omega))
    have hE:=exponent_lower206 k n hPrev.le
    have hE':exponent206 k n ≤ exponent206 (k+1) n:=by rw[exponent206];omega
    have hG:=prefix_reverse_gap237 (k+1) n (by omega) hNo
    have hBudget:=reverse_budget_bound237 (k+1) n
    by_contra! hBad
    have hF:5^(k+1) ≤ 2*(5^(k+1)-coeff (k+1) n):=by omega
    have H:=Nat.mul_le_mul_right (5*n) hF
    have J:5^(k+1)*(5*n) ≤ 10*(5^(k+1)-coeff (k+1) n)*n:=by nlinarith only[H]
    have K:=Nat.le_of_mul_le_mul_left (J.trans hG) (by positivity)
    omega

private def ReverseLinear237 (n:ℕ) : Prop :=
  ∀ k:ℕ,10*k+10 < n → 5^k < 2*coeff k n

theorem no_descent_reverse_linear237 (n:ℕ) (hNo:∀ j:ℕ,n ≤ T^[j] n) :
    ReverseLinear237 n :=
  fun k hk=>reverse_linear237 k n hk (fun i _=>hNo i)


theorem reverse_filter237 (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n : ℕ, P n → 10*k+10 < n → 5^k ≤ 2*coeff k n) :
    5^k * ((Finset.range (5^k)).filter P).card ≤ 5^k*(10*k+11)+2*17^k := by
  let U := Finset.range (5^k)
  let B := U.filter P
  let L := B.filter (fun n => 10*k+10 < n)
  let S := B.filter (fun n => ¬10*k+10 < n)
  have hSL : S.card ≤ 10*k+11 := by
    calc
      S.card ≤ (Finset.range (10*k+11)).card := by
        apply Finset.card_le_card
        intro n hn
        exact Finset.mem_range.mpr (by have H := (Finset.mem_filter.mp hn).2;omega)
      _ = _ := Finset.card_range _
  have hL : 5^k*L.card ≤ 2*17^k := by
    have hSub : L⊆U := fun n hn=>(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = ∑ n ∈ L, 5^k := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ L, 2*coeff k n := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := (Finset.mem_filter.mp hn).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        exact hP n h2 h1
      _ ≤ ∑ n ∈ U, 2*coeff k n :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (by intro n hn hnot;exact Nat.zero_le _)
      _ = _ := by rw [←Finset.mul_sum];dsimp [U];rw [sum_coeff]
  have hSplit := Finset.card_filter_add_card_filter_not (s:=B) (fun n=>10*k+10<n)
  change L.card+S.card=B.card at hSplit
  change 5^k*B.card≤_
  have hS := Nat.mul_le_mul_left (5^k) hSL
  nlinarith only[hL,hS,congrArg (fun x:ℕ=>5^k*x) hSplit]

/-- The same power-saving stopping-time count with the smaller
linear exceptional term, uniformly at every depth. -/
theorem prefix_bad_count237 (k : ℕ) :
    5^k*prefixBadCount206 k ≤ 5^k*(10*k+11)+2*17^k := by
  classical
  exact reverse_filter237 k (fun n=>∀ j≤k,n≤T^[j] n)
    (fun n h hn=>(reverse_linear237 k n hn h).le)

/-- Two adjacent rational bounds for log_3(5). For any k ≤ 1298,
a period exponent necessarily satisfies 157e ≤ 230k. We use only
exact integer powers and a 157-entry residue certificate. -/
private theorem multiply_residue237 (k:ℕ) :
    (230*(k%157))%157=(230*k)%157 := by
  conv_rhs => rw [Nat.mul_mod]
  conv_lhs => rw [Nat.mul_mod]
  simp only [Nat.mod_mod]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem period_exponent_upper237 (k e:ℕ) (hk:0  <  k) (hle:k ≤ 1298)
    (hC:3^e  <  5^k) : 157*e ≤ 230*k := by
  have H:=Nat.pow_lt_pow_left hC (by decide:1142≠0)
  rw [←pow_mul,←pow_mul,mul_comm k 1142] at H
  have J:=Nat.pow_lt_pow_left (by decide:(5:ℕ)^1142 < 3^1673) hk.ne'
  rw[←pow_mul,←pow_mul] at J
  have E:1142*e < 1673*k:=by
    rw[mul_comm 1142 e]
    exact (Nat.pow_lt_pow_iff_right (by decide:1 < (3:ℕ))).mp (H.trans J)
  by_contra! h
  have hEq:157*e=230*k+1:=by omega
  have hK:1142 < k:=by omega
  have hePos : 1 ≤ e := by omega
  have E' : 230*k=156+157*(e-1):=by omega
  have hMod:(230*k)%157=156:=by rw[E',Nat.add_mul_mod_self_left]
  have R:(230*(k%157))%157=156:=by rwa[multiply_residue237]
  have hTable : ∀ t : Fin 157, (230*t.val)%157 = 156 → t.val = 43 := by decide
  have hr := hTable ⟨k%157,Nat.mod_lt _ (by decide)⟩ R
  change k%157=43 at hr
  omega

/-- All except the two closest residue classes have a uniform
rational gap: 75 times the coefficient is less than 74 times
the denominator. This avoids thousands of huge-power comparisons. -/
private theorem period_gap_away237 (k e:ℕ) (hk:0 < k)
    (hD:157*e+2 ≤ 230*k) : 75*3^e < 74*5^k := by
  have H:=Nat.pow_lt_pow_left (by decide:(3:ℕ)^230 < 5^157) hk.ne'
  rw[←pow_mul,←pow_mul] at H
  have J:3^(157*e+2) ≤ 3^(230*k):=Nat.pow_le_pow_right (by decide:0 < (3:ℕ)) hD
  have K:9*(3^e)^157  <  (5^k)^157 := by
    calc
      _=3^(157*e+2):=by rw[pow_add,mul_comm 157 e,pow_mul];norm_num;ring
      _ <  (5:ℕ)^(157*k):=J.trans_lt H
      _=_:=by rw[mul_comm 157 k,pow_mul]
  have hP:(75*3^e)^157  <  (74*5^k)^157 := by
    rw[mul_pow,mul_pow]
    calc
      _ ≤ (9*74^157)*(3^e)^157:=Nat.mul_le_mul_right _ (by decide)
      _=74^157*(9*(3^e)^157):=by ring
      _ <  _:=Nat.mul_lt_mul_of_pos_left K (by positivity)
  by_contra! h
  exact hP.not_ge (Nat.pow_le_pow_left h 157)

private def specialGap237 (k e:ℕ) : Prop :=
  5^k*(82*k-23*e) < 10*(5^k-3^e)*830001

private instance (k e:ℕ) : Decidable (specialGap237 k e) := by
  unfold specialGap237
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem special_period_zero237 (q:ℕ) (hq:1 ≤ q) (hle:q ≤ 8) :
    specialGap237 (157*q) (230*q) := by
  interval_cases q <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem special_period_one237 (q:ℕ) (hle:q ≤ 7) :
    specialGap237 (114+157*q) (167+230*q) := by
  interval_cases q <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem special_period237 (k e:ℕ) (hk:0 < k) (hle:k ≤ 1298)
    (hD:157*e ≤ 230*k) (hSmall:230*k < 157*e+2) :
    specialGap237 k e := by
  let q:=k/157
  let r:=k%157
  have hr:r < 157:=Nat.mod_lt _ (by decide)
  have he:k=157*q+r:=by dsimp[q,r];omega
  have hq:q ≤ 8:=by dsimp[q];omega
  have hDiff : 230*k=(230*k-157*e)+157*e:=by omega
  have hd : 230*k-157*e<157:=by omega
  have hMod : (230*k)%157=0 ∨ (230*k)%157=1 := by
    rw[hDiff,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    omega
  have hR:(230*r)%157=0 ∨ (230*r)%157=1:=by dsimp[r];rw[multiply_residue237];exact hMod
  have hTable : ∀ t : Fin 157, (230*t.val)%157=0 ∨ (230*t.val)%157=1 →
      t.val=0 ∨ t.val=114 := by decide
  rcases hTable ⟨r,hr⟩ hR with h0|h1
  · change r=0 at h0
    have hq1:1 ≤ q:=by omega
    have H:k=157*q:=by omega
    have E:e=230*q:=by omega
    rw[H,E]
    exact special_period_zero237 q hq1 hq
  · change r=114 at h1
    have hq7:q ≤ 7:=by omega
    have H:k=114+157*q:=by omega
    have E:e=167+230*q:=by omega
    rw[H,E]
    exact special_period_one237 q hq7

theorem cycle_minimum_1298_237 {k n:ℕ} (hn:0 < n) (hk:0 < k) (hle:k ≤ 1298)
    (hRet:T^[k] n=n) (hNo:∀ j ≤ k,n ≤ T^[j] n) : n ≤ 830000 := by
  have hG:=prefix_reverse_gap237 k n hn hNo
  rw[coeff_exponent206] at hG
  let e:=exponent206 k n
  let M:ℕ:=5^k
  let C:ℕ:=3^e
  change 10*(M-C)*n ≤ M*(82*k-23*e) at hG
  have hC:=period_coeff_lt219 hk hn hRet
  rw[coeff_exponent206] at hC
  change C < M at hC
  have hD:=period_exponent_upper237 k e hk hle hC
  by_cases hAway:157*e+2 ≤ 230*k
  · have hRat:=period_gap_away237 k e hk hAway
    change 75*C < 74*M at hRat
    have hGap:M ≤ 75*(M-C):=by omega
    have hG':10*(M-C)*n ≤ M*(82*k):=
      hG.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have L:=Nat.mul_le_mul_right (10*n) hGap
    have R:=Nat.mul_le_mul_left 75 hG'
    have U:M*(10*n) ≤ M*(6150*k):=by nlinarith only[L,R]
    have V:=Nat.le_of_mul_le_mul_left U (show 0 < M by dsimp[M];positivity)
    omega
  · have B:=special_period237 k e hk hle hD (by omega)
    change M*(82*k-23*e) < 10*(M-C)*830001 at B
    by_contra! h
    have U:=Nat.mul_le_mul_left (10*(M-C)) (show 830001 ≤ n by omega)
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_22237 : ∀ j:Fin 32, shortDescentTest219 (704+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_23237 : ∀ j:Fin 32, shortDescentTest219 (736+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_24237 : ∀ j:Fin 32, shortDescentTest219 (768+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_25237 : ∀ j:Fin 32, shortDescentTest219 (800+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_26237 : ∀ j:Fin 32, shortDescentTest219 (832+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_27237 : ∀ j:Fin 32, shortDescentTest219 (864+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_28237 : ∀ j:Fin 32, shortDescentTest219 (896+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_29237 : ∀ j:Fin 32, shortDescentTest219 (928+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_30237 : ∀ j:Fin 32, shortDescentTest219 (960+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_31237 : ∀ j:Fin 32, shortDescentTest219 (992+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_32237 : ∀ j:Fin 32, shortDescentTest219 (1024+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_33237 : ∀ j:Fin 32, shortDescentTest219 (1056+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_34237 : ∀ j:Fin 32, shortDescentTest219 (1088+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_35237 : ∀ j:Fin 32, shortDescentTest219 (1120+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_36237 : ∀ j:Fin 32, shortDescentTest219 (1152+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_37237 : ∀ j:Fin 32, shortDescentTest219 (1184+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_38237 : ∀ j:Fin 32, shortDescentTest219 (1216+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_39237 : ∀ j:Fin 32, shortDescentTest219 (1248+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_40237 : ∀ j:Fin 32, shortDescentTest219 (1280+j.val)=true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem descent_block_41237 : ∀ j:Fin 32, shortDescentTest219 (1312+j.val)=true := by decide

private theorem descent_table237 (q:ℕ) (hq:q<1344) : shortDescentTest219 q=true := by
  by_cases hs:q<704
  · exact short_test219 q hs
  let i:=q%32
  let j:=q/32
  have hi:i<32:=Nat.mod_lt _ (by decide)
  have hj:22≤j ∧ j<42:=by dsimp[j];omega
  obtain ⟨hjlo,hjhi⟩:=hj
  have H:q=32*j+i:=by dsimp[j,i];omega
  rw[H]
  interval_cases j
  · exact descent_block_22237 ⟨i,hi⟩
  · exact descent_block_23237 ⟨i,hi⟩
  · exact descent_block_24237 ⟨i,hi⟩
  · exact descent_block_25237 ⟨i,hi⟩
  · exact descent_block_26237 ⟨i,hi⟩
  · exact descent_block_27237 ⟨i,hi⟩
  · exact descent_block_28237 ⟨i,hi⟩
  · exact descent_block_29237 ⟨i,hi⟩
  · exact descent_block_30237 ⟨i,hi⟩
  · exact descent_block_31237 ⟨i,hi⟩
  · exact descent_block_32237 ⟨i,hi⟩
  · exact descent_block_33237 ⟨i,hi⟩
  · exact descent_block_34237 ⟨i,hi⟩
  · exact descent_block_35237 ⟨i,hi⟩
  · exact descent_block_36237 ⟨i,hi⟩
  · exact descent_block_37237 ⟨i,hi⟩
  · exact descent_block_38237 ⟨i,hi⟩
  · exact descent_block_39237 ⟨i,hi⟩
  · exact descent_block_40237 ⟨i,hi⟩
  · exact descent_block_41237 ⟨i,hi⟩

theorem small_cycle_descent237 (n:ℕ) (hn:40<n) (hN:n≤830000) :
    ∃ k:ℕ,T^[k] n<n := by
  by_cases hR:OpenResidue (n%625)
  · let q:=n/625
    let r:=n%625
    have hq:q<1344:=by dsimp[q];omega
    have hN':n=625*q+r:=by dsimp[q,r];omega
    have hList:r∈openList219:=(openList_eq219 _).mp hR
    have H:=List.all_eq_true.mp (descent_table237 q hq) r hList
    obtain ⟨j,hj,hJ⟩:=List.any_eq_true.mp H
    exact ⟨j,by rw[hN'];exact of_decide_eq_true hJ⟩
  · exact residue_descent n hn hR

/-- Globally excludes every competing positive cycle of period up
to 1298, not merely cycles whose starting points are in a finite
search range. The reverse gap theorem proves the finite bound. -/
theorem cycle_hits237 (n k:ℕ) (hn:0<n) (hk:0<k) (hle:k≤1298)
    (hRet:T^[k] n=n) : ∃ j:ℕ,T^[j] n=2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall:n≤40
    · exact small_hits n hn hsmall
    · have hD:∃ j:ℕ,T^[j] n<n:=by
        by_contra! H
        obtain ⟨j,hj⟩:=small_cycle_descent237 n (by omega)
          (cycle_minimum_1298_237 hn hk hle hRet (fun i _=>H i))
        exact (H j).not_gt hj
      obtain ⟨j,hj⟩:=hD
      have hR':T^[k] (T^[j] n)=T^[j] n:=by
        rw[←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,hRet]
      obtain ⟨l,hl⟩:=ih (T^[j] n) hj (iterate_pos j n hn) hR'
      exact ⟨l+j,by rw[Function.iterate_add_apply,hl]⟩

private def NoCycle237 (n:ℕ) : Prop :=
  ∀ k:ℕ,0<k → k≤1298 → T^[k] n≠n

theorem no_descent_no_cycle237 (n:ℕ) (hn:40<n) (h:∀ k:ℕ,n≤T^[k] n) :
    NoCycle237 n := by
  intro k hk hle hRet
  have H:=cycle_minimum_1298_237 (by omega) hk hle hRet (fun i _=>h i)
  obtain ⟨j,hj⟩:=small_cycle_descent237 n hn H
  exact (h j).not_gt hj


end Pentagon189

namespace OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R2
open OMA.S_sierpinski_pentagon_cycle_entry_conjecture
open Pentagon189

/-- Only the residual classes of R1, restricted to the explicit
all-depth high-slope test (a zero-density set), remain. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({51,301,551} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → LinearSlope206 n → AdaptiveSlope206 n → NoCycle237 n → ReverseSlope237 n → ReverseLinear237 n → CoalescenceBarrier223 n → ¬certifiedResidue223 n → ReverseBarrier228 n → ¬ReverseForbidden228 n → ¬PureForbidden228 n → ∃ k : ℕ, T^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({131,256,506} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → LinearSlope206 n → AdaptiveSlope206 n → NoCycle237 n → ReverseSlope237 n → ReverseLinear237 n → CoalescenceBarrier223 n → ¬certifiedResidue223 n → ReverseBarrier228 n → ¬ReverseForbidden228 n → ¬PureForbidden228 n → ∃ k : ℕ, T^[k] n < n

def H3 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({111,136,211,336,361,386,461,486,511,586} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → LinearSlope206 n → AdaptiveSlope206 n → NoCycle237 n → ReverseSlope237 n → ReverseLinear237 n → CoalescenceBarrier223 n → ¬certifiedResidue223 n → ReverseBarrier228 n → ¬ReverseForbidden228 n → ¬PureForbidden228 n → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sierpinski_pentagon_cycle_entry_conjecture.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hbig : 40 < n
    · by_cases hCoal : ∃ y k j : ℕ, 0 < y ∧ y < n ∧ T^[k] n=T^[j] y
      · obtain ⟨y,k,j,hy,hyn,hM⟩:=hCoal
        exact hits_transfer223 n y k j hM (ih y hyn hy)
      have hBarrier : CoalescenceBarrier223 n := by
        intro y k j hy hyn hM
        exact hCoal ⟨y,k,j,hy,hyn,hM⟩
      have hNo : ¬certifiedResidue223 n := by
        intro h
        exact hCoal (certified_coalescence223 n h)
      have hReverse := reverse_barrier228 n hBarrier
      have hAvoidReverse := barrier_avoids_reverse228 n hBarrier
      have hAvoidPure := barrier_avoids_pure228 n hBarrier
      have h86 : n%625≠86 := by
        intro H
        exact hNo (residue86_certified223 n H)
      have hD : ∃ k : ℕ, T^[k] n < n := by
        by_contra! h
        have hH := no_descent_high n h
        have hP := no_descent_persistent n hn h
        have hLinear := no_descent_linear206 n h
        have hAdaptive := no_descent_adaptive206 n h
        have hShort := no_descent_no_cycle237 n hbig h
        have hRS := no_descent_reverse_slope237 n hn h
        have hRL := no_descent_reverse_linear237 n h
        by_cases c1 : n%625 ∈ ({51,301,551} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h1 n c1 hbig hH hP hLinear hAdaptive hShort hRS hRL hBarrier hNo hReverse hAvoidReverse hAvoidPure
          exact (h k).not_gt hk
        by_cases c2 : n%625 ∈ ({131,256,506} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h2 n c2 hbig hH hP hLinear hAdaptive hShort hRS hRL hBarrier hNo hReverse hAvoidReverse hAvoidPure
          exact (h k).not_gt hk
        by_cases c3 : n%625 ∈ ({111,136,211,336,361,386,461,486,511,586} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h3 n c3 hbig hH hP hLinear hAdaptive hShort hRS hRL hBarrier hNo hReverse hAvoidReverse hAvoidPure
          exact (h k).not_gt hk
        have hR : ¬ OpenResidue (n%625) := by
          unfold OpenResidue
          simp only [Finset.mem_insert,Finset.mem_singleton] at *
          omega
        obtain ⟨k,hk⟩ := residue_descent n hbig hR
        exact (h k).not_gt hk
      obtain ⟨k,hk⟩ := hD
      obtain ⟨j,hj⟩ := ih (T^[k] n) hk (iterate_pos k n hn)
      exact ⟨j+k,by rw [Function.iterate_add_apply,hj]⟩
    · exact small_hits n hn (by omega)

end OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R2
