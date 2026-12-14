import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The number of distinct prime factors in OEIS A396967

The entry asks whether every term has exactly two distinct prime factors.
We prove a bound for the residue condition alone, then apply the domain
restriction in the entry (A024619). No search over a bounded range is used.
-/

namespace A396967

/-- For positive `s`, this is the prime-by-prime statement of rad(s) ∣ k. -/
def Supported (s k : ℕ) : Prop := ∀ r : ℕ, Nat.Prime r → r ∣ s → r ∣ k

/-- The residue condition of OEIS A396967. At remainder zero the second
antecedent fails, so no convention for the radical of zero is needed. -/
def residueProperty (k : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → Supported s k → ¬ Supported k (s % k) → Supported (s % k) k

variable {k p q M A B x y D L t r : ℕ}

private lemma Supported.mul (hx : Supported x k) (hy : Supported y k) :
    Supported (x * y) k := by
  intro r hr hd
  exact (hr.dvd_mul.mp hd).elim (hx r hr) (hy r hr)

private lemma Supported.pow (hx : Supported x k) (n : ℕ) : Supported (x ^ n) k :=
  fun r hr hd => hx r hr (hr.dvd_of_dvd_pow hd)

private lemma supportedOfDvd (hx : x ∣ k) : Supported x k :=
  fun _ _ hd => hd.trans hx

private lemma primeNotDvd {z : ℕ} (hr : Nat.Prime r) (hd : r ∣ D)
    (hc : Nat.Coprime z D) : ¬ r ∣ z :=
  hr.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd)

/-- Transfer the condition to a divisor D. The prime r must occur to its
full multiplicity in D so that multiplying by L still misses that prime. -/
private lemma transfer (hk : 0 < k) (h : residueProperty k) (he : k = L * D)
    (hr : Nat.Prime r) (hd : r ∣ D) (hl : ¬r ∣ L)
    (ht : 0 < t) (hs : Supported t k) (hc : Nat.Coprime t D) :
    Supported (t % D) k := by
  have hlp : 0 < L := Nat.pos_of_ne_zero (by intro e; simp [e] at he; omega)
  have hld : L ∣ k := he.symm ▸ Nat.dvd_mul_right L D
  have hres : L * t % k = L * (t % D) := he.symm ▸ Nat.mul_mod_mul_left L t D
  have hcm : Nat.Coprime (t % D) D := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact hc.symm
  have hn : ¬Supported k (L * t % k) := by
    intro bad
    have hrd : r ∣ k := hd.trans (he.symm ▸ Nat.dvd_mul_left D L)
    have hh := bad r hr hrd
    rw [hres] at hh
    exact (hr.dvd_mul.mp hh).elim hl (primeNotDvd hr hd hcm)
  have hh := h _ (Nat.mul_pos hlp ht) ((supportedOfDvd hld).mul hs) hn
  rw [hres] at hh
  exact fun a ha had => hh a ha (had.trans (Nat.dvd_mul_left _ _))

private lemma atMostTwo (hall : ∀ r, Nat.Prime r → r ∣ k → r = p ∨ r = q) :
    k.primeFactors.card ≤ 2 := by
  have sub : k.primeFactors ⊆ ({p,q} : Finset ℕ) := by
    intro r hr
    simpa using hall r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le p ({q} : Finset ℕ))

/-- The two smallest prime divisors have been removed with all multiplicities. -/
private structure Frame (k p q M A B : ℕ) : Prop where
  pos : 0 < k
  prop : residueProperty k
  pmin : p = k.minFac
  hp : Nat.Prime p
  hq : Nat.Prime q
  pq : p < q
  qm : q < M
  pmC : Nat.Coprime p M
  qmC : Nat.Coprime q M
  eq : k = p ^ (A+1) * q ^ (B+1) * M

private lemma strip (hn : 0 < k) (hk : k ≠ 1) :
    ∃ n a, 0 < n ∧ ¬k.minFac ∣ n ∧ k = k.minFac ^ (a+1) * n := by
  obtain ⟨e,n,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne'
    k.minFac (Nat.minFac_prime hk).ne_one
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at he
    exact (hd (he ▸ Nat.minFac_dvd k)).elim
  | succ a =>
    exact ⟨n,a,Nat.pos_of_ne_zero (by intro eq; simp [eq] at he; omega),hd,he⟩

private lemma makeFrame (h : residueProperty k) (hc : 2 < k.primeFactors.card) :
    ∃ p q M A B, Frame k p q M A B := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; simp [he] at hc)
  have hk1 : k ≠ 1 := by intro he; simp [he] at hc
  let p := k.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hk1
  obtain ⟨N,A,hn,hpn,he⟩ := strip hk hk1
  have hn1 : N ≠ 1 := by
    intro eq
    apply (not_le.mpr hc)
    apply atMostTwo (p := p) (q := p)
    intro r hr hd
    rw [he,eq,mul_one] at hd
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd))
  let q := N.minFac
  have hq : Nat.Prime q := Nat.minFac_prime hn1
  have hqn : q ∣ N := Nat.minFac_dvd N
  have hnk : N ∣ k := he.symm ▸ Nat.dvd_mul_left _ _
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (hqn.trans hnk))
    (by intro eq; apply hpn; change p ∣ N; rw [eq]; exact hqn)
  obtain ⟨M,B,hm,hqm,hf⟩ := strip hn hn1
  have hmn : M ∣ N := hf.symm ▸ Nat.dvd_mul_left _ _
  have hm1 : M ≠ 1 := by
    intro eq
    apply (not_le.mpr hc)
    apply atMostTwo (p := p) (q := q)
    intro r hr hd
    rw [he,hf,eq,mul_one] at hd
    exact (hr.dvd_mul.mp hd).imp
      (fun d => (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d))
      (fun d => (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow d))
  have hlt : q < M := lt_of_le_of_ne
    (Nat.minFac_le_of_dvd (show 2 ≤ M by omega) hmn) (by intro eq; exact hqm (eq ▸ dvd_refl _))
  refine ⟨p,q,M,A,B,hk,h,rfl,hp,hq,hpq,hlt,hp.coprime_iff_not_dvd.mpr
    (fun d => hpn (d.trans hmn)),hq.coprime_iff_not_dvd.mpr hqm,?_⟩
  exact he.trans (by rw [hf, mul_assoc])

/-- The first power of p carrying x across D moves it by less than a
factor of p past the threshold. -/
private lemma cross (hp : 1 < p) (hx : 0 < x) (hxd : x < D) :
    ∃ n : ℕ, 0 < n ∧ D ≤ p ^ n * x ∧ p ^ n * x < p * D := by
  have hex : ∃ n : ℕ, D ≤ p ^ n * x :=
    ⟨D, (Nat.lt_pow_self hp).le.trans (Nat.le_mul_of_pos_right _ hx)⟩
  have h := Nat.find_spec hex
  refine ⟨Nat.find hex,?_,h,?_⟩
  · by_contra! e
    rw [show Nat.find hex = 0 by omega,pow_zero,one_mul] at h
    omega
  · generalize eq : Nat.find hex = n at *
    cases n with
    | zero => simp [hxd.not_ge] at h
    | succ n =>
      have hprev := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
      rw [pow_succ',mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hprev (by omega)

private lemma pureCross (hp : 1 < p) (hd : 1 < D) :
    ∃ n : ℕ, 0 < n ∧ D ≤ p ^ n ∧ p ^ n < p * D := by
  simpa using cross hp (by decide : 0 < 1) hd

/-- A small quotient cannot absorb a prime factor ≥ p. -/
private lemma misses (hd : 0 < D) (lo : D ≤ t) (hi : t < p * D)
    (hpr : p ≤ r) (hrt : r ∣ t) (hc : Nat.Coprime r D) :
    ¬r ∣ t % D := by
  intro he
  have hm : r ∣ D * (t / D) := (Nat.dvd_add_iff_right he).mpr (by
    rw [Nat.mod_add_div]; exact hrt)
  have hle := Nat.le_of_dvd (Nat.div_pos lo hd) (hc.dvd_of_dvd_mul_left hm)
  have hlt := (Nat.div_lt_iff_lt_mul hd).mpr hi
  omega

private lemma coprimeMod (hc : Nat.Coprime t D) : Nat.Coprime (t % D) D := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec]
  exact hc.symm

private lemma oneMod {x : ℕ} (h : x % D = 1) : x ≡ 1 [MOD D] := by
  exact (Nat.mod_modEq x D).symm.trans (h ▸ Nat.ModEq.refl (x % D))

namespace Frame

variable (f : Frame k p q M A B)
include f

private lemma pqC : Nat.Coprime p q :=
  f.hp.coprime_iff_not_dvd.mpr (fun d => f.pq.ne ((Nat.prime_dvd_prime_iff_eq f.hp f.hq).mp d))

private lemma Mpos : 0 < M := f.hq.pos.trans f.qm

private lemma Mgt : 1 < M := f.hq.one_lt.trans f.qm

private lemma ps : Supported p k := by
  apply supportedOfDvd
  rw [f.eq]
  exact (dvd_pow_self p (Nat.succ_ne_zero A)).trans
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))

private lemma qs : Supported q k := by
  apply supportedOfDvd
  rw [f.eq]
  exact (dvd_pow_self q (Nat.succ_ne_zero B)).trans
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))

private lemma residualM (ht : 0 < t) (hs : Supported t k) (hc : Nat.Coprime t M) :
    Supported (t % M) k := by
  obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd f.Mgt.ne'
  have hcop := (f.pmC.pow_left (A+1)).mul_left (f.qmC.pow_left (B+1))
  exact transfer f.pos f.prop f.eq hr hrm (primeNotDvd hr hrm hcop) ht hs hc

private lemma residualQM (ht : 0 < t) (hs : Supported t k) (hc : Nat.Coprime t (q*M)) :
    Supported (t % (q*M)) k := by
  obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd f.Mgt.ne'
  have hcop := (f.pmC.pow_left (A+1)).mul_left (f.qmC.pow_left B)
  have he : k = p ^ (A+1) * q ^ B * (q * M) := by rw [f.eq,pow_succ q]; ring
  exact transfer f.pos f.prop he hr (hrm.trans (Nat.dvd_mul_left _ _))
    (primeNotDvd hr hrm hcop) ht hs hc

/-- Once p and the prime divisors of M are excluded, a nontrivial
supported remainder has least prime factor q. -/
private lemma least {z : ℕ} (hs : Supported z k) (hn : ¬p ∣ z)
    (hc : Nat.Coprime z M) (hz : z ≠ 1) : z.minFac = q := by
  have hr := Nat.minFac_prime hz
  have hd := Nat.minFac_dvd z
  have h := hs _ hr hd
  rw [f.eq,hr.dvd_mul,hr.dvd_mul] at h
  rcases h with ((d|d)|d)
  · exact (hn (((Nat.prime_dvd_prime_iff_eq hr f.hp).mp (hr.dvd_of_dvd_pow d)) ▸ hd)).elim
  · exact (Nat.prime_dvd_prime_iff_eq hr f.hq).mp (hr.dvd_of_dvd_pow d)
  · exact (primeNotDvd hr d hc hd).elim

private lemma onlyOne {z : ℕ} (hs : Supported z k) (hn : ¬p ∣ z)
    (hc : Nat.Coprime z M) (hqn : ¬q ∣ z) : z = 1 := by
  by_contra hz
  exact hqn (by rw [← f.least hs hn hc hz]; exact Nat.minFac_dvd z)

/-- A mixed product just crossing M has remainder 1. -/
private lemma mixed {x : ℕ} (hx : 0 < x) (hxm : x < M) (hs : Supported x k)
    (hq : q ∣ x) (hc : Nat.Coprime x M) :
    ∃ v : ℕ, 0 < v ∧ M ≤ p ^ v * x ∧ p ^ v * x < p * M ∧
      p ^ v * x % M = 1 := by
  obtain ⟨v,hv,lo,hi⟩ := cross f.hp.one_lt hx hxm
  have ht := Nat.mul_pos (pow_pos f.hp.pos v) hx
  have htC := (f.pmC.pow_left v).mul_left hc
  refine ⟨v,hv,lo,hi,f.onlyOne (f.residualM ht ((f.ps.pow v).mul hs) htC) ?_
    (coprimeMod htC) ?_⟩
  · exact misses f.Mpos lo hi le_rfl
      ((dvd_pow_self p hv.ne').trans (Nat.dvd_mul_right _ _)) f.pmC
  · exact misses f.Mpos lo hi f.pq.le (hq.trans (Nat.dvd_mul_left _ _)) f.qmC

private lemma qCross :
    ∃ v : ℕ, 0 < v ∧ p ^ v < M ∧ M ≤ p ^ v * q ∧ p ^ v * q < p * M ∧
      p ^ v * q % M = 1 := by
  obtain ⟨v,hv,lo,hi,he⟩ := f.mixed f.hq.pos f.qm f.qs (dvd_refl _) f.qmC
  have hlt : p ^ v < M := Nat.lt_of_mul_lt_mul_right
    (hi.trans (by rw [mul_comm M q]; exact Nat.mul_lt_mul_of_pos_right f.pq f.Mpos))
  exact ⟨v,hv,hlt,lo,hi,he⟩

/-- If q² were below M, two mixed crossings would give the same
residue after cancelling q, though only one is divisible by q. -/
private lemma Mbound : M ≤ q ^ 2 := by
  by_contra! h
  obtain ⟨v,_,hv,_,_,he⟩ := f.qCross
  obtain ⟨w,_,_,hi,hf⟩ := f.mixed (pow_pos f.hq.pos 2) h (f.qs.pow 2)
    (dvd_pow_self q (by decide : 2 ≠ 0)) (f.qmC.pow_left 2)
  rw [pow_two,← mul_assoc] at hi hf
  have hw : p ^ w * q < M := Nat.lt_of_mul_lt_mul_right
    (hi.trans (by rw [mul_comm M q]; exact Nat.mul_lt_mul_of_pos_right f.pq f.Mpos))
  have hcon : q * p ^ v ≡ q * (p ^ w * q) [MOD M] := by
    rw [mul_comm q,mul_comm q]; exact (oneMod he).trans (oneMod hf).symm
  have heq := (Nat.ModEq.cancel_left_of_coprime f.qmC.symm hcon).eq_of_lt_of_lt hv hw
  exact (f.hq.coprime_iff_not_dvd.mp (f.pqC.pow_left v).symm)
    (by rw [heq]; exact Nat.dvd_mul_left _ _)

/-- The first pure crossing of M can leave only 1 or q. -/
private lemma pureOptions {u : ℕ} (hu : 0 < u) (lo : M ≤ p ^ u) (hi : p ^ u < p * M) :
    p ^ u % M = 1 ∨ p ^ u % M = q := by
  have hc := f.pmC.pow_left u
  have hs := f.residualM (pow_pos f.hp.pos u) (f.ps.pow u) hc
  have hn := misses f.Mpos lo hi le_rfl (dvd_pow_self p hu.ne') f.pmC
  by_cases he : p ^ u % M = 1
  · exact Or.inl he
  have hl := f.least hs hn (coprimeMod hc) he
  have hp : Nat.Prime (p ^ u % M) := by
    by_contra hnp
    have hz : 0 < p ^ u % M := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    have hle := Nat.minFac_sq_le_self hz hnp
    rw [hl] at hle
    exact (Nat.mod_lt _ f.Mpos).not_ge (f.Mbound.trans hle)
  exact Or.inr (hp.minFac_eq.symm.trans hl)

/-- The first pure crossing of M cannot leave 1. Cancelling p^v
against the mixed crossing would identify q with a power of p. -/
private lemma pureM :
    ∃ u : ℕ, 0 < u ∧ M ≤ p ^ u ∧ p ^ u < p * M ∧ p ^ u % M = q := by
  obtain ⟨u,hu,lo,hi⟩ := pureCross f.hp.one_lt f.Mgt
  refine ⟨u,hu,lo,hi,(f.pureOptions hu lo hi).resolve_left ?_⟩
  intro he
  obtain ⟨v,hv,hlt,_,_,hf⟩ := f.qCross
  have hvu := (pow_lt_pow_iff_right₀ f.hp.one_lt).mp (hlt.trans_le lo)
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hvu.le
  have heq : p ^ u = p ^ v * p ^ w := by rw [hw,pow_add]
  have hpv : p ≤ p ^ v := by simpa using pow_le_pow_right₀ f.hp.one_lt.le hv
  have hwlt : p ^ w < M := Nat.lt_of_mul_lt_mul_left
    (show p ^ v * p ^ w < p ^ v * M by
      rw [← heq]; exact hi.trans_le (Nat.mul_le_mul_right _ hpv))
  have hcon := (oneMod he).trans (oneMod hf).symm
  rw [heq] at hcon
  have heq' := (Nat.ModEq.cancel_left_of_coprime (f.pmC.pow_left v).symm hcon).eq_of_lt_of_lt
    hwlt f.qm
  exact f.hq.coprime_iff_not_dvd.mp (f.pqC.pow_left w).symm (by rw [heq'])

/-- The first pure crossing of qM leaves 1 because the remainder misses
every prime dividing k. -/
private lemma pureQM :
    ∃ d : ℕ, 0 < d ∧ q*M ≤ p ^ d ∧ p ^ d < p * (q*M) ∧ p ^ d % (q*M) = 1 := by
  have hqM : 1 < q*M := f.hq.one_lt.trans_le (Nat.le_mul_of_pos_right q f.Mpos)
  obtain ⟨d,hd,lo,hi⟩ := pureCross f.hp.one_lt hqM
  have hc := f.pqC.mul_right f.pmC
  have hs := f.residualQM (pow_pos f.hp.pos d) (f.ps.pow d) (hc.pow_left d)
  have hn := misses (by omega) lo hi le_rfl (dvd_pow_self p hd.ne') hc
  have hz := coprimeMod (hc.pow_left d)
  exact ⟨d,hd,lo,hi,f.onlyOne hs hn (hz.of_dvd_right (Nat.dvd_mul_left _ _))
    (primeNotDvd f.hq (Nat.dvd_mul_right _ _) hz)⟩

end Frame

/-- Uniqueness of a power congruent to one in a multiplicative interval
of width M. The ratio of two distinct powers would lie strictly between
1 and M and still be congruent to 1. -/
private lemma powerOrder (hp : 1 < p) (hm : 1 < M) (lo : p*M ≤ p ^ x)
    (hi : p ^ y < p*M*M) (hx : p ^ x ≡ 1 [MOD M]) (hy : p ^ y ≡ 1 [MOD M]) :
    y ≤ x := by
  by_contra! h
  obtain ⟨z,he⟩ := Nat.exists_eq_add_of_le h.le
  rw [he,pow_add] at hi hy
  have hlt : p ^ z < M := Nat.lt_of_mul_lt_mul_left
    (hi.trans_le (Nat.mul_le_mul_right _ lo))
  have hcon := (hx.mul_right (p ^ z)).symm.trans hy
  rw [one_mul] at hcon
  have hz := hcon.eq_of_lt_of_lt hlt hm
  have hbig : p ≤ p ^ z := by
    simpa using pow_le_pow_right₀ hp.le (show 1 ≤ z by omega)
  omega

private lemma quotientEq {z : ℕ} (hd : 0 < D) (lo : D ≤ t) (hi : t < p*D)
    (he : t % D = z) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ t = z + a*D := by
  refine ⟨t / D,Nat.div_pos lo hd,(Nat.div_lt_iff_lt_mul hd).mpr hi,?_⟩
  rw [← he,mul_comm,Nat.mod_add_div]

namespace Frame

variable (f : Frame k p q M A B)
include f

private lemma predCoprime : Nat.Coprime (p-1) (q*M) := by
  have hd : q*M ∣ k := by
    have he : k = p ^ (A+1) * q ^ B * (q * M) := by rw [f.eq,pow_succ q]; ring
    rw [he]; exact Nat.dvd_mul_left _ _
  apply Nat.coprime_of_dvd
  intro r hr hrd hrg
  have hle : p ≤ r := f.pmin ▸ Nat.minFac_le_of_dvd hr.two_le (hrg.trans hd)
  have hp := f.hp.one_lt
  have hrle := Nat.le_of_dvd (show 0 < p-1 by omega) hrd
  omega

private lemma thirdQuotient {d : ℕ} (lo : q*M ≤ p ^ d) (hi : p ^ d < p*(q*M))
    (he : p ^ d % (q*M) = 1) : p ^ d = 1 + (p-1)*q*M := by
  obtain ⟨m,hm,hmp,hme⟩ := quotientEq (Nat.mul_pos f.hq.pos f.Mpos) lo hi he
  have hcon := (Nat.modEq_sub f.hp.one_lt.le).pow d
  rw [one_pow,hme] at hcon
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ 1 + m*(q*M) by omega)).mp hcon.symm
  rw [Nat.add_sub_cancel_left] at hdiv
  have hle := Nat.le_of_dvd hm (f.predCoprime.dvd_of_dvd_mul_right hdiv)
  rw [hme,show m = p-1 by omega,mul_assoc]

/-- The three crossings yield two linear equations in M and a third
relation with M eliminated. -/
private lemma equations :
    ∃ u v a b : ℕ, 0 < v ∧ v < u ∧ 0 < a ∧ a < p ∧ 0 < b ∧ b < p ∧
      p ^ u = q + a*M ∧ p ^ v * q = 1 + b*M ∧ a*p ^ v + b = (p-1)*q := by
  obtain ⟨u,_,ulo,uhi,ue⟩ := f.pureM
  obtain ⟨v,hv,vlt,vlo,vhi,ve⟩ := f.qCross
  obtain ⟨d,_,dlo,dhi,de⟩ := f.pureQM
  have hu : v < u := (pow_lt_pow_iff_right₀ f.hp.one_lt).mp (vlt.trans_le ulo)
  obtain ⟨a,ha,hap,hua⟩ := quotientEq f.Mpos ulo uhi ue
  obtain ⟨b,hb,hbp,hvb⟩ := quotientEq f.Mpos vlo vhi ve
  have hdm := f.thirdQuotient dlo dhi de
  have hdcon := (oneMod de).of_dvd (Nat.dvd_mul_left M q)
  have hucon : p ^ u ≡ q [MOD M] := by
    simpa only [ue] using (Nat.mod_modEq (p ^ u) M).symm
  have huvcon : p ^ (u+v) ≡ 1 [MOD M] := by
    rw [pow_add,mul_comm]
    exact (hucon.mul_left (p ^ v)).trans (oneMod ve)
  have hdlo : p*M ≤ p ^ d := (Nat.mul_le_mul_right _ f.pq.le).trans dlo
  have hdhi : p ^ d < p*M*M := by
    rw [mul_assoc]
    exact dhi.trans (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right f.qm f.Mpos) f.hp.pos)
  have huvlo : p*M ≤ p ^ (u+v) := by
    have hpv : p ≤ p ^ v := by simpa using pow_le_pow_right₀ f.hp.one_lt.le hv
    rw [pow_add,mul_comm]; exact Nat.mul_le_mul ulo hpv
  have huvhi : p ^ (u+v) < p*M*M := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right uhi (pow_pos f.hp.pos v)).trans
      (Nat.mul_lt_mul_of_pos_left vlt (Nat.mul_pos f.hp.pos f.Mpos))
  have heq : d = u+v := le_antisymm
    (powerOrder f.hp.one_lt f.Mgt huvlo hdhi huvcon hdcon)
    (powerOrder f.hp.one_lt f.Mgt hdlo huvhi hdcon huvcon)
  refine ⟨u,v,a,b,hv,hu,ha,hap,hb,hbp,hua,hvb,?_⟩
  apply Nat.mul_right_cancel f.Mpos
  apply Nat.add_left_cancel (n := 1)
  calc
    1 + (a*p ^ v+b)*M = (1+b*M) + a*M*p ^ v := by ring
    _ = p ^ (u+v) := by rw [← hvb,pow_add,hua]; ring
    _ = 1 + (p-1)*q*M := heq ▸ hdm

end Frame

section Algebra

variable {a b u v w : ℕ}

/-- When u=v+w, the three equations imply an identity in the variable p^v.
Its two constant terms are smaller than p^v as soon as v ≥ 2. -/
private lemma squareIdentity (hu : p ^ (v+w) = q + a*M) (hv : p ^ v*q = 1 + b*M)
    (he : a*p ^ v + b = (p-1)*q) :
    a*(p-1) + ((p-1)*b*p ^ w)*p ^ v =
      b*b + (a*a*p ^ v + 2*a*b)*p ^ v := by
  have haux : b*p ^ (v+w)+a = (p-1)*q*q := by
    calc
      b*p ^ (v+w)+a = b*q + a*(1+b*M) := by rw [hu]; ring
      _ = (a*p ^ v+b)*q := by rw [← hv]; ring
      _ = (p-1)*q*q := by rw [he]
  calc
    a*(p-1) + ((p-1)*b*p ^ w)*p ^ v = (p-1)*(b*p ^ (v+w)+a) := by rw [pow_add]; ring
    _ = ((p-1)*q)^2 := by rw [haux]; ring
    _ = (a*p ^ v+b)^2 := by rw [he]
    _ = b*b + (a*a*p ^ v + 2*a*b)*p ^ v := by ring

private lemma largeExponentImpossible (hp : Nat.Prime p) (hv : 2 ≤ v) (hw : 0 < w)
    (ha : 0 < a) (hap : a < p) (hb : 0 < b) (hbp : b < p)
    (hu : p ^ (v+w) = q + a*M) (he : p ^ v*q = 1 + b*M)
    (hf : a*p ^ v + b = (p-1)*q) : False := by
  have h := squareIdentity hu he hf
  have hp1 := hp.one_lt
  have hbig : p*p ≤ p ^ v := by simpa [pow_two] using pow_le_pow_right₀ hp1.le hv
  have ha' := (Nat.mul_lt_mul_of_lt_of_lt hap (show p-1 < p by omega)).trans_le hbig
  have hb' := (Nat.mul_lt_mul_of_lt_of_lt hbp hbp).trans_le hbig
  have hmod := congrArg (fun t => t % p ^ v) h
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] at hmod
  rw [hmod] at h
  have hlin := Nat.mul_right_cancel (pow_pos hp.pos v) (Nat.add_left_cancel h)
  have hdiv : p ∣ 2*a*b := by
    have hd : p ∣ a*a*p ^ v :=
      (dvd_pow_self p (show v ≠ 0 by omega)).trans (Nat.dvd_mul_left _ _)
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [← hlin]
    exact (dvd_pow_self p hw.ne').trans (Nat.dvd_mul_left _ _)
  have htwo : p = 2 := by
    have hd := (hp.dvd_mul.mp ((hp.dvd_mul.mp hdiv).resolve_right
      (fun d => hbp.not_ge (Nat.le_of_dvd hb d)))).resolve_right
      (fun d => hap.not_ge (Nat.le_of_dvd ha d))
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  subst p
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  subst a b
  norm_num at hlin
  have hvw := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    (show 2 ^ v < 2 ^ w by omega)
  have hd : 2 ^ v ∣ 2 ^ w := pow_dvd_pow _ hvw.le
  rw [hlin] at hd
  have hd2 := (Nat.dvd_add_iff_right (dvd_refl (2 ^ v))).mpr hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

end Algebra

namespace Frame

variable (f : Frame k p q M A B)
include f

/-- The only remaining set of three possible prime divisors is {2,3,5},
and 5 would have to occur exactly once. -/
private lemma exceptional : p = 2 ∧ q = 3 ∧ M = 5 := by
  obtain ⟨u,v,a,b,hv,hvu,ha,hap,hb,hbp,hu,he,hf⟩ := f.equations
  have hv1 : v = 1 := by
    by_contra hv1
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hvu.le
    rw [hw] at hu
    exact largeExponentImpossible f.hp (by omega) (by omega) ha hap hb hbp hu he hf
  rw [hv1,pow_one] at he hf
  have hp := f.hp.one_lt
  have hpq := f.pq
  have hle : q ≤ p+1 := Nat.le_of_mul_le_mul_left (a := q) (b := p+1)
    (c := p-1) (by
      rw [← hf,mul_add,mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) (by omega)
  have hoddp := f.hp.eq_two_or_odd
  have hoddq := f.hq.eq_two_or_odd
  have h2 : p = 2 := by omega
  have h3 : q = 3 := by omega
  have hb1 : b = 1 := by omega
  rw [h2,h3,hb1,one_mul] at he
  exact ⟨h2,h3,by omega⟩

/-- The final obstruction is 27 ≡ 7 (mod 10). Multiplying both sides
by the cofactor of 10 preserves the missing prime 5. -/
private lemma impossible : False := by
  obtain ⟨h2,h3,h5⟩ := f.exceptional
  subst p q M
  have he : k = 2 ^ A * 3 ^ (B+1) * 10 := by
    rw [f.eq,pow_succ 2]
    ring
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hn : ¬5 ∣ 2 ^ A * 3 ^ (B+1) := by
    intro d
    rcases h5.dvd_mul.mp d with d | d
    · exact (by decide : ¬5 ∣ 2) (h5.dvd_of_dvd_pow d)
    · exact (by decide : ¬5 ∣ 3) (h5.dvd_of_dvd_pow d)
  have hs : Supported 27 k := f.qs.pow 3
  have hz := transfer f.pos f.prop he h5 (by decide) hn (by decide : 0 < 27) hs (by decide)
  have hd := hz 7 h7 (by decide)
  rw [f.eq,h7.dvd_mul,h7.dvd_mul] at hd
  rcases hd with ((d|d)|d)
  · exact (by decide : ¬7 ∣ 2) (h7.dvd_of_dvd_pow d)
  · exact (by decide : ¬7 ∣ 3) (h7.dvd_of_dvd_pow d)
  · exact (by decide : ¬7 ∣ 5) d

end Frame

/-- The residue condition alone forces at most two distinct prime factors. -/
theorem at_most_two (h : residueProperty k) : k.primeFactors.card ≤ 2 := by
  by_contra! hc
  obtain ⟨_,_,_,_,_,f⟩ := makeFrame h hc
  exact f.impossible

/-- The answer to the question in OEIS A396967. The domain A024619 consists
of integers with at least two distinct prime divisors, excluding 1. -/
theorem exactly_two (domain : 2 ≤ k.primeFactors.card) (h : residueProperty k) :
    k.primeFactors.card = 2 := le_antisymm (at_most_two h) domain

/-- Equivalent formulation using the explicit non-prime-power restriction. -/
theorem of_not_prime_power (hk : 2 ≤ k) (hn : ¬IsPrimePow k) (h : residueProperty k) :
    k.primeFactors.card = 2 := by
  have hp : k.minFac ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
  have hpos := Finset.card_pos.mpr ⟨_,hp⟩
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hn
  exact exactly_two (by omega) h

/-- The product of distinct prime divisors, for use at positive arguments. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

theorem supported_iff_rad_dvd (hx : 0 < x) : Supported x k ↔ rad x ∣ k := by
  constructor
  · intro h
    by_cases hk : k = 0
    · rw [hk]; exact dvd_zero _
    have sub : x.primeFactors ⊆ k.primeFactors := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hpr,h p hpr (Nat.dvd_of_mem_primeFactors hp),hk⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
      (Nat.prod_primeFactors_dvd k)
  · intro hd p hp hpd
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hpd,hx.ne'⟩
    exact (Finset.dvd_prod_of_mem (fun p => p) hm).trans hd

/-- Literal radical-divisibility version of the question. -/
theorem of_radicals (hk : 2 ≤ k) (hn : ¬IsPrimePow k)
    (h : ∀ s : ℕ, 0 < s → rad s ∣ k → ¬rad k ∣ s % k → rad (s % k) ∣ k) :
    k.primeFactors.card = 2 := by
  apply of_not_prime_power hk hn
  intro s hs hsupp hmiss
  rw [supported_iff_rad_dvd (show 0 < k by omega)] at hmiss
  have hr : 0 < s % k := Nat.pos_of_ne_zero (by intro he; simp [he] at hmiss)
  exact (supported_iff_rad_dvd hr).mpr (h s hs ((supported_iff_rad_dvd hs).mp hsupp) hmiss)

end A396967
