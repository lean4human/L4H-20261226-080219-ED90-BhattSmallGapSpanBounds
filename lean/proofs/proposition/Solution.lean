import Target
import Mathlib.Tactic

private lemma ed90_prime_strictMono : StrictMono bhattPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma ed90_prime_isPrime (k : ℕ) : (bhattPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma ed90_exists_index {q : ℕ} (hq : q.Prime) : ∃ k : ℕ, bhattPrime k = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

private lemma ed90_prime_zero : bhattPrime 0 = 2 := by
  have hge : 2 ≤ bhattPrime 0 := (ed90_prime_isPrime 0).two_le
  obtain ⟨k, hk⟩ := ed90_exists_index Nat.prime_two
  have hle : bhattPrime 0 ≤ bhattPrime k := ed90_prime_strictMono.monotone (Nat.zero_le k)
  omega

private def ed90GapOk (d : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y ∧ y ≤ x + d) && ed90GapOk d (y :: rest)

private lemma ed90_chain_step (d : ℕ) :
    ∀ (l : List ℕ) (a b m : ℕ),
      ed90GapOk d l = true →
      l.head? = some a → l.getLast? = some b →
      a ≤ m → m < b →
      ∃ x ∈ l, m < x ∧ x ≤ m + d
  | [], _, _, _, _, hhead, _, _, _ => by simp at hhead
  | [x], a, b, m, _, hhead, hlast, h1, h2 => by
      simp at hhead hlast
      omega
  | x :: y :: rest, a, b, m, hch, hhead, hlast, h1, h2 => by
      simp at hhead
      subst hhead
      simp only [ed90GapOk, Bool.and_eq_true, decide_eq_true_eq] at hch
      by_cases hmy : m < y
      · exact ⟨y, by simp, hmy, by omega⟩
      · have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
        obtain ⟨z, hz_mem, hz1, hz2⟩ := ed90_chain_step d (y :: rest) y b m hch.2 rfl hlast' (by omega) h2
        exact ⟨z, List.mem_cons_of_mem x hz_mem, hz1, hz2⟩

private lemma ed90_step_from_list (d a b : ℕ) (l : List ℕ)
    (hgap : ed90GapOk d l = true) (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (hprimes : ∀ x ∈ l, x.Prime)
    (i e : ℕ) (hi : bhattPrime i = a) (he : bhattPrime e = b) :
    ∀ j : ℕ, i ≤ j → j < e → bhattPrime (j + 1) ≤ bhattPrime j + d := by
  intro j hj1 hj2
  have hlow : a ≤ bhattPrime j := by
    rw [← hi]
    exact ed90_prime_strictMono.monotone hj1
  have hhigh : bhattPrime j < b := by
    rw [← he]
    exact ed90_prime_strictMono hj2
  obtain ⟨x, hx_mem, hx_gt, hx_le⟩ := ed90_chain_step d l a b (bhattPrime j) hgap hhead hlast hlow hhigh
  obtain ⟨m, hm_eq⟩ := ed90_exists_index (hprimes x hx_mem)
  have hjm : j < m := by
    by_contra h
    push Not at h
    have := ed90_prime_strictMono.monotone h
    omega
  have hle : bhattPrime (j + 1) ≤ bhattPrime m := ed90_prime_strictMono.monotone hjm
  omega

private lemma ed90_no_prime_gap (d k : ℕ)
    (hcomp : ∀ m : ℕ, bhattPrime k < m → m ≤ bhattPrime k + d → ¬ m.Prime) :
    bhattPrime k + d < bhattPrime (k + 1) := by
  by_contra h
  push Not at h
  have hgt : bhattPrime k < bhattPrime (k + 1) := ed90_prime_strictMono (Nat.lt_succ_self k)
  exact hcomp (bhattPrime (k + 1)) hgt h (ed90_prime_isPrime (k + 1))

private lemma ed90_no_prime_prev (d k : ℕ) (hk : 0 < k)
    (hcomp : ∀ m : ℕ, bhattPrime k - d ≤ m → m < bhattPrime k → ¬ m.Prime) :
    bhattPrime (k - 1) + d < bhattPrime k := by
  by_contra h
  push Not at h
  have hlt : bhattPrime (k - 1) < bhattPrime k := ed90_prime_strictMono (by omega)
  exact hcomp (bhattPrime (k - 1)) (by omega) hlt (ed90_prime_isPrime (k - 1))

private lemma ed90_cluster_zero (d b : ℕ) (l : List ℕ)
    (hgap : ed90GapOk d l = true) (hhead : l.head? = some 2) (hlast : l.getLast? = some b)
    (hprimes : ∀ x ∈ l, x.Prime)
    (hcomp : ∀ m : ℕ, b < m → m ≤ b + d → ¬ m.Prime) :
    ∃ n : ℕ, bhattCluster d 0 n ∧ bhattSpan 0 n = b - 2 := by
  have hb_prime : b.Prime := hprimes b (List.mem_of_getLast? hlast)
  obtain ⟨e, he⟩ := ed90_exists_index hb_prime
  refine ⟨e + 1, ⟨Nat.succ_pos e, Or.inl rfl, ?_, ?_⟩, ?_⟩
  · intro j hj
    have hstep := ed90_step_from_list d 2 b l hgap hhead hlast hprimes 0 e ed90_prime_zero he j (Nat.zero_le j) (by omega)
    simpa using hstep
  · have h1 : 0 + (e + 1) - 1 = e := by omega
    have h2 : 0 + (e + 1) = e + 1 := by omega
    rw [h1, h2]
    apply ed90_no_prime_gap d e
    rw [he]
    exact hcomp
  · unfold bhattSpan
    have h1 : 0 + (e + 1) - 1 = e := by omega
    rw [h1, he, ed90_prime_zero]

private lemma ed90_cluster_pos_gt (d b : ℕ) (l : List ℕ)
    (hgap : ed90GapOk d l = true) (hhead : l.head? = some 2) (hlast : l.getLast? = some b)
    (hprimes : ∀ x ∈ l, x.Prime)
    {i n : ℕ} (hi : 0 < i) (hcl : bhattCluster d i n) :
    b < bhattPrime i := by
  by_contra hle
  push Not at hle
  have hb_prime : b.Prime := hprimes b (List.mem_of_getLast? hlast)
  obtain ⟨e, he⟩ := ed90_exists_index hb_prime
  have hie : i ≤ e := by
    by_contra h
    push Not at h
    have := ed90_prime_strictMono h
    omega
  have hstep := ed90_step_from_list d 2 b l hgap hhead hlast hprimes 0 e ed90_prime_zero he (i - 1) (Nat.zero_le _) (by omega)
  have h1 : i - 1 + 1 = i := by omega
  rw [h1] at hstep
  rcases hcl.2.1 with rfl | hgap_i
  · omega
  · omega

private lemma ed90_span_le_of_mod_block (d K b : ℕ) (hK : 0 < K)
    (P : ℕ → Prop)
    (hP_mod : ∀ x y : ℕ, x % K = y % K → (P x ↔ P y))
    (hblock : ∀ r : ℕ, r < K → P r → ∃ g : ℕ, g ≤ b ∧ ∀ t : ℕ, 1 ≤ t → t ≤ d → ¬ P (r + g + t))
    {i n : ℕ} (hcl : bhattCluster d i n)
    (hAllP : ∀ j : ℕ, j < n → P (bhattPrime (i + j))) :
    bhattSpan i n ≤ b := by
  have hr_lt : bhattPrime i % K < K := Nat.mod_lt _ hK
  have hP0 : P (bhattPrime i) := by simpa using hAllP 0 hcl.1
  have hPr : P (bhattPrime i % K) := (hP_mod (bhattPrime i) (bhattPrime i % K) (Nat.mod_mod _ _).symm).mp hP0
  obtain ⟨g, hg_le, hg_block⟩ := hblock (bhattPrime i % K) hr_lt hPr
  unfold bhattSpan
  by_contra hgt
  push Not at hgt
  have hnpos : 0 < n := hcl.1
  have hex : ∃ j : ℕ, j < n ∧ bhattPrime i + g < bhattPrime (i + j) :=
    ⟨n - 1, by omega, by
      have h1 : i + (n - 1) = i + n - 1 := by omega
      rw [h1]
      omega⟩
  classical
  let j0 : ℕ := Nat.find hex
  have hj0_spec : j0 < n ∧ bhattPrime i + g < bhattPrime (i + j0) := Nat.find_spec hex
  have hj0_pos : 0 < j0 := by
    by_contra h
    have hj0z : j0 = 0 := by omega
    rw [hj0z] at hj0_spec
    simp at hj0_spec
  have hj0_prev : bhattPrime (i + (j0 - 1)) ≤ bhattPrime i + g := by
    by_contra h
    push Not at h
    exact Nat.find_min hex (show j0 - 1 < j0 by omega) ⟨by omega, h⟩
  have hstep : bhattPrime (i + (j0 - 1) + 1) ≤ bhattPrime (i + (j0 - 1)) + d :=
    hcl.2.2.1 (j0 - 1) (by omega)
  have hidx : i + (j0 - 1) + 1 = i + j0 := by omega
  rw [hidx] at hstep
  let t : ℕ := bhattPrime (i + j0) - (bhattPrime i + g)
  have ht1 : 1 ≤ t := by omega
  have htd : t ≤ d := by omega
  have hmod_eq : bhattPrime (i + j0) % K = (bhattPrime i % K + g + t) % K := by
    have heq : bhattPrime (i + j0) = bhattPrime i + (g + t) := by omega
    rw [heq, Nat.add_assoc]; simp only [Nat.add_mod, Nat.mod_mod]
  have hPj0 : P (bhattPrime (i + j0)) := hAllP j0 hj0_spec.1
  have hPmod := (hP_mod _ _ hmod_eq).mp hPj0
  exact hg_block t ht1 htd hPmod

private def ed90List2 : List ℕ := [2, 3, 5, 7]
private def ed90List4 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private def ed90List6 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
private def ed90List10a : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def ed90List10b : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private lemma ed90List2_primes : ∀ x ∈ ed90List2, x.Prime := by
  intro x hx; simp [ed90List2] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num

private lemma ed90List4_primes : ∀ x ∈ ed90List4, x.Prime := by
  intro x hx
  simp only [ed90List4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ed90List6_primes : ∀ x ∈ ed90List6, x.Prime := by
  intro x hx
  simp only [ed90List6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ed90List10a_primes : ∀ x ∈ ed90List10a, x.Prime := by
  intro x hx
  simp only [ed90List10a, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private lemma ed90List10b_primes : ∀ x ∈ ed90List10b, x.Prime := by
  intro x hx
  simp only [ed90List10b, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def cop6b (x : ℕ) : Bool := x % 2 != 0 && x % 3 != 0
private def cop30b (x : ℕ) : Bool := x % 2 != 0 && x % 3 != 0 && x % 5 != 0
private def cop210b (x : ℕ) : Bool := x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0

private def hasBlock (cop : ℕ → Bool) (d b r : ℕ) : Bool :=
  (List.range (b + 1)).any fun g =>
    (List.range d).all fun t => !cop (r + g + (t + 1))

private def allBlocked (cop : ℕ → Bool) (K d b : ℕ) : Bool :=
  (List.range K).all fun r => !cop r || hasBlock cop d b r

private lemma allBlocked_6 : allBlocked cop6b 6 2 2 = true := by decide
private lemma allBlocked_30 : allBlocked cop30b 30 4 16 = true := by decide
private lemma allBlocked_210 : allBlocked cop210b 210 6 78 = true := by decide

private lemma extract_block (cop : ℕ → Bool) (K d b : ℕ) (hall : allBlocked cop K d b = true) :
    ∀ r : ℕ, r < K → cop r = true → ∃ g : ℕ, g ≤ b ∧ ∀ t : ℕ, 1 ≤ t → t ≤ d → cop (r + g + t) ≠ true := by
  intro r hr hcop
  unfold allBlocked at hall
  rw [List.all_eq_true] at hall
  have h1 := hall r (List.mem_range.mpr hr)
  simp only [hcop, Bool.not_true, Bool.false_or] at h1
  unfold hasBlock at h1
  rw [List.any_eq_true] at h1
  obtain ⟨g, hg_mem, hg_all⟩ := h1
  refine ⟨g, Nat.lt_succ_iff.mp (List.mem_range.mp hg_mem), ?_⟩
  intro t ht1 htd hbad
  rw [List.all_eq_true] at hg_all
  have h2 := hg_all (t - 1) (List.mem_range.mpr (by omega))
  have h3 : t - 1 + 1 = t := by omega
  rw [h3, hbad] at h2
  simp at h2

private lemma prime_gt_cop6 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : cop6b p = true := by
  unfold cop6b
  have h2 : p % 2 ≠ 0 := fun h => by
    have := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 2 this with h1 | h2 <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h2 <;> omega
  have h2' : p % 2 = 1 := by omega
  simp [h2', h3]

private lemma prime_gt_cop30 {p : ℕ} (hp : p.Prime) (hgt : 23 < p) : cop30b p = true := by
  unfold cop30b
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h5 : p % 5 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h2' : p % 2 = 1 := by omega
  simp [h2', h3, h5]

private lemma prime_gt_cop210 {p : ℕ} (hp : p.Prime) (hgt : 89 < p) : cop210b p = true := by
  unfold cop210b
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h5 : p % 5 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h7 : p % 7 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h2' : p % 2 = 1 := by omega
  simp [h2', h3, h5, h7]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- bhattUnique 2 5 2
    refine ⟨?_, ?_⟩
    · exact ed90_cluster_zero 2 7 ed90List2 rfl rfl rfl ed90List2_primes
        (fun m h1 h2 => by interval_cases m <;> norm_num)
    · intro i n hi hcl
      have hgt : 7 < bhattPrime i := ed90_cluster_pos_gt 2 7 ed90List2 rfl rfl rfl ed90List2_primes hi hcl
      have hle : bhattSpan i n ≤ 2 := ed90_span_le_of_mod_block 2 6 2 (by omega)
        (fun x => cop6b x = true)
        (fun x y hxy => by
          unfold cop6b
          have h2 : x % 2 = y % 2 := by omega
          have h3 : x % 3 = y % 3 := by omega
          simp [h2, h3])
        (extract_block cop6b 6 2 2 allBlocked_6)
        hcl
        (fun j _ => prime_gt_cop6 (ed90_prime_isPrime (i + j)) (by
          have := ed90_prime_strictMono.monotone (Nat.le_add_right i j); omega))
      exact ⟨hle, by omega⟩
  · -- bhattUnique 4 21 16
    refine ⟨?_, ?_⟩
    · exact ed90_cluster_zero 4 23 ed90List4 rfl rfl rfl ed90List4_primes
        (fun m h1 h2 => by interval_cases m <;> norm_num)
    · intro i n hi hcl
      have hgt : 23 < bhattPrime i := ed90_cluster_pos_gt 4 23 ed90List4 rfl rfl rfl ed90List4_primes hi hcl
      have hle : bhattSpan i n ≤ 16 := ed90_span_le_of_mod_block 4 30 16 (by omega)
        (fun x => cop30b x = true)
        (fun x y hxy => by
          unfold cop30b
          have h2 : x % 2 = y % 2 := by omega
          have h3 : x % 3 = y % 3 := by omega
          have h5 : x % 5 = y % 5 := by omega
          simp [h2, h3, h5])
        (extract_block cop30b 30 4 16 allBlocked_30)
        hcl
        (fun j _ => prime_gt_cop30 (ed90_prime_isPrime (i + j)) (by
          have := ed90_prime_strictMono.monotone (Nat.le_add_right i j); omega))
      exact ⟨hle, by omega⟩
  · -- bhattUnique 6 87 78
    refine ⟨?_, ?_⟩
    · exact ed90_cluster_zero 6 89 ed90List6 rfl rfl rfl ed90List6_primes
        (fun m h1 h2 => by interval_cases m <;> norm_num)
    · intro i n hi hcl
      have hgt : 89 < bhattPrime i := ed90_cluster_pos_gt 6 89 ed90List6 rfl rfl rfl ed90List6_primes hi hcl
      have hle : bhattSpan i n ≤ 78 := ed90_span_le_of_mod_block 6 210 78 (by omega)
        (fun x => cop210b x = true)
        (fun x y hxy => by
          unfold cop210b
          have h2 : x % 2 = y % 2 := by omega
          have h3 : x % 3 = y % 3 := by omega
          have h5 : x % 5 = y % 5 := by omega
          have h7 : x % 7 = y % 7 := by omega
          simp [h2, h3, h5, h7])
        (extract_block cop210b 210 6 78 allBlocked_210)
        hcl
        (fun j _ => prime_gt_cop210 (ed90_prime_isPrime (i + j)) (by
          have := ed90_prime_strictMono.monotone (Nat.le_add_right i j); omega))
      exact ⟨hle, by omega⟩
  · -- d=10, i=0, span 111
    exact ed90_cluster_zero 10 113 ed90List10a rfl rfl rfl ed90List10a_primes
      (fun m h1 h2 => by interval_cases m <;> norm_num)
  · -- d=10, 331..467, span 136
    obtain ⟨i, hi⟩ := ed90_exists_index (by norm_num : Nat.Prime 331)
    obtain ⟨e, he⟩ := ed90_exists_index (by norm_num : Nat.Prime 467)
    have hi_pos : 0 < i := by
      by_contra h
      have hiz : i = 0 := by omega
      rw [hiz, ed90_prime_zero] at hi
      omega
    have hie : i < e := by
      by_contra h
      push Not at h
      have := ed90_prime_strictMono.monotone h
      omega
    refine ⟨i, e - i + 1, hi_pos, ?_, hi, ?_, ?_⟩
    · refine ⟨by omega, Or.inr ?_, ?_, ?_⟩
      · apply ed90_no_prime_prev 10 i hi_pos
        rw [hi]
        intro m h1 h2
        interval_cases m <;> norm_num
      · intro j hj
        exact ed90_step_from_list 10 331 467 ed90List10b rfl rfl rfl ed90List10b_primes i e hi he (i + j) (by omega) (by omega)
      · have h1 : i + (e - i + 1) - 1 = e := by omega
        have h2 : i + (e - i + 1) = e + 1 := by omega
        rw [h1, h2]
        apply ed90_no_prime_gap 10 e
        rw [he]
        intro m h1 h2
        interval_cases m <;> norm_num
    · have h1 : i + (e - i + 1) - 1 = e := by omega
      rw [h1, he]
    · unfold bhattSpan
      have h1 : i + (e - i + 1) - 1 = e := by omega
      rw [h1, hi, he]
