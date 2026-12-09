import CannasHarness.CodexAIGCChapter24FootballEuclideanOverlap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Cannas §24.5 PDF158:b006–159:b001. Actual open quotient charts at
the literal two-weight negative moment level. Only topology. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch24Football
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)

abbrev FootballQ (k l : ℕ) (C : ℝ) :=
  letI := footballLevelAction k l (-C/2)
  MulAction.orbitRel.Quotient Circle (FootballLevel k l (-C/2))

def footballQ_mk (k l : ℕ) (C : ℝ) (z : FootballLevel k l (-C/2)) : FootballQ k l C := by
  letI := footballLevelAction k l (-C/2)
  exact Quotient.mk _ z

abbrev footballNorthInvariant (k l : ℕ) (C : ℝ) :=
  {v : FootballInvariantRange k l (-C/2) // (l : ℝ) * v.val.1 < C}

def footballNorthGaugeLevel (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (w : footballGaugeDisk l C) : FootballLevel k l (-C/2) :=
  ⟨footballGauge k l C w.val,(footballGauge_on_level k l C w.val hk w.property).2⟩

private def northFormula (k l : ℕ) (C : ℝ) (w : ℂ) : ℝ × ℂ :=
  footballInvariant k l (footballGauge k l C w)

private theorem northFormula_continuous (k l : ℕ) (C : ℝ) :
    Continuous (northFormula k l C) := by
  have hρ : Continuous (footballGaugeRadius k l C) :=
    ((continuous_const.sub (continuous_const.mul Complex.continuous_normSq)).div_const _).sqrt
  exact Complex.continuous_normSq.prodMk
    (((Complex.continuous_ofReal.comp hρ).pow l).mul (Complex.continuous_conj.pow k))

def footballNorthMap (k l : ℕ) (C : ℝ) (hk : 0 < k) (w : footballGaugeDisk l C) :
    footballNorthInvariant k l C :=
  ⟨⟨northFormula k l C w.val, ⟨footballNorthGaugeLevel k l C hk w,rfl⟩⟩,w.property⟩

private theorem northMap_continuous (k l : ℕ) (C : ℝ) (hk : 0 < k) :
    Continuous (footballNorthMap k l C hk) :=
  ((northFormula_continuous k l C).comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

/-- A genuine positive gauge representative obtained by a kth unit root
of the phase of the original first coordinate. -/
theorem footballNorthGauge_hits (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (z : FootballLevel k l (-C/2)) (hn : z.val.1 ≠ 0) :
    ∃ (w : footballGaugeDisk l C) (g : Circle),
      (footballAction k l).smul g z.val = footballGauge k l C w.val := by
  let g := Circle.exp (footballOverlapAngle k z.val.1 z.val.1)
  let w := (g : ℂ)^l * z.val.2
  have hphase : (g : ℂ)^k*z.val.1 = (‖z.val.1‖ : ℂ) :=
    footballOverlapAngle_positive_phase k hk z.val.1 z.val.1
  have hnorm : Complex.normSq w = Complex.normSq z.val.2 := by
    unfold w
    rw [map_mul,map_pow,Circle.normSq_coe,one_pow,one_mul]
  have hlevel := z.property
  unfold footballMoment at hlevel
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : (l : ℝ)*Complex.normSq w < C := by
    rw [hnorm]
    linarith [mul_pos hkR (Complex.normSq_pos.mpr hn)]
  have hr : footballGaugeRadius k l C w = ‖z.val.1‖ := by
    unfold footballGaugeRadius
    rw [hnorm]
    have hh : (C-(l : ℝ)*Complex.normSq z.val.2)/(k : ℝ) = Complex.normSq z.val.1 := by
      rw [div_eq_iff hkR.ne']
      linarith
    rw [hh,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨w,hw⟩,g,Prod.ext ?_ rfl⟩
  change (g : ℂ)^k*z.val.1 = (footballGaugeRadius k l C w : ℂ)
  rw [hr,hphase]

/-- Exact fibers of the positive first gauge map on the actual orbits. -/
theorem footballNorthGauge_orbit_iff (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (w v : footballGaugeDisk l C) :
    letI := footballLevelAction k l (-C/2)
    letI := footballGaugeResidualAction k l C
    MulAction.orbitRel Circle _ (footballNorthGaugeLevel k l C hk w)
        (footballNorthGaugeLevel k l C hk v) ↔
      MulAction.orbitRel (circleRoots k) (footballGaugeDisk l C) w v := by
  letI := footballLevelAction k l (-C/2)
  letI := footballGaugeResidualAction k l C
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff,
    MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,h⟩
    have hv : footballGaugeRadius k l C v.val > 0 :=
      (footballGauge_on_level k l C v.val hk v.property).1
    have hw : footballGaugeRadius k l C w.val > 0 :=
      (footballGauge_on_level k l C w.val hk w.property).1
    have he := congrArg (fun z : FootballLevel k l (-C/2) => z.val.1) h
    change (g : ℂ)^k*(footballGaugeRadius k l C v.val : ℂ) =
      (footballGaugeRadius k l C w.val : ℂ) at he
    have hr := congrArg Complex.normSq he
    rw [map_mul,map_pow,Circle.normSq_coe,one_pow,one_mul,Complex.normSq_ofReal,Complex.normSq_ofReal] at hr
    have hrad : footballGaugeRadius k l C v.val = footballGaugeRadius k l C w.val := by
      nlinarith [mul_pos hv hw]
    rw [← hrad] at he
    have hg : g^k=1 := by
      apply Circle.coe_eq_one.mp
      rw [Circle.coe_pow]
      apply mul_right_cancel₀ (show (footballGaugeRadius k l C v.val : ℂ) ≠ 0 by exact_mod_cast hv.ne')
      simpa only [one_mul] using he
    exact ⟨⟨g,hg⟩,Subtype.ext (congrArg (fun z : FootballLevel k l (-C/2) => z.val.2) h)⟩
  · rintro ⟨g,hg⟩
    refine ⟨g.val, Subtype.ext ?_⟩
    have he := footballGaugeRotate_ambient k l C g v.val
    change (footballAction k l).smul g.val (footballGauge k l C v.val) =
      footballGauge k l C w.val
    rw [← he]
    exact congrArg (footballGauge k l C) (congrArg Subtype.val hg)

private theorem northMap_surjective (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    Function.Surjective (footballNorthMap k l C hk) := by
  letI := footballLevelAction k l (-C/2)
  rintro ⟨⟨v,z,rfl⟩,hv⟩
  have hz : z.val.1 ≠ 0 := by
    intro hn
    have h := z.property
    unfold footballMoment at h
    rw [hn,map_zero,mul_zero,zero_add] at h
    change (l : ℝ)*Complex.normSq z.val.2 < C at hv
    linarith
  obtain ⟨w,g,he⟩ := footballNorthGauge_hits k l C hk z hz
  refine ⟨w, Subtype.ext (Subtype.ext ?_)⟩
  exact (football_orbitRel_iff_invariant k l hk hl hkl (-C/2) (by linarith) z
    (footballNorthGaugeLevel k l C hk w)).mp ⟨g,Subtype.ext he⟩

private theorem northMap_eq_iff (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) (w v : footballGaugeDisk l C) :
    letI := footballGaugeResidualAction k l C
    footballNorthMap k l C hk w = footballNorthMap k l C hk v ↔
      MulAction.orbitRel (circleRoots k) (footballGaugeDisk l C) w v := by
  letI := footballLevelAction k l (-C/2)
  letI := footballGaugeResidualAction k l C
  have hh : footballNorthMap k l C hk w = footballNorthMap k l C hk v ↔
      footballInvariant k l (footballNorthGaugeLevel k l C hk w).val =
      footballInvariant k l (footballNorthGaugeLevel k l C hk v).val :=
    ⟨fun h => congrArg (fun z : footballNorthInvariant k l C => z.val.val) h,
     fun h => Subtype.ext (Subtype.ext h)⟩
  rw [hh, ← football_orbitRel_iff_invariant k l hk hl hkl (-C/2) (by linarith)]
  exact footballNorthGauge_orbit_iff k l C hk w v

theorem footballNorthMap_proper (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l) :
    IsProperMap (footballNorthMap k l C hk) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨northMap_continuous k l C hk,?_⟩
  intro K hK
  let f : footballNorthInvariant k l C → ℝ × ℂ := fun v => v.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have he : Subtype.val '' (footballNorthMap k l C hk ⁻¹' K) =
      northFormula k l C ⁻¹' (f '' K) := by
    ext w
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨footballNorthMap k l C hk w,hw,rfl⟩
    · rintro ⟨t,ht,he⟩
      have hw : (l : ℝ)*Complex.normSq w < C := by
        change (l : ℝ)*(northFormula k l C w).1 < C
        rw [← he]
        exact t.property
      refine ⟨⟨w,hw⟩,?_,rfl⟩
      have hEq : footballNorthMap k l C hk ⟨w,hw⟩ = t :=
        Subtype.ext (Subtype.ext he.symm)
      change footballNorthMap k l C hk ⟨w,hw⟩ ∈ K
      rwa [hEq]
  rw [Subtype.isCompact_iff,he]
  have hClosed := (hK.image hf).isClosed.preimage (northFormula_continuous k l C)
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (C/(l : ℝ)))).of_isClosed_subset hClosed ?_
  rintro w ⟨t,_,he⟩
  have hw : (l : ℝ)*Complex.normSq w < C := by
    change (l : ℝ)*(northFormula k l C w).1 < C
    rw [← he]
    exact t.property
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq,le_div_iff₀ (by exact_mod_cast hl)]
  linarith

private def footballNorthDiskHomeomorphInvariant (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    letI := footballGaugeResidualAction k l C
    MulAction.orbitRel.Quotient (circleRoots k) (footballGaugeDisk l C) ≃ₜ
      footballNorthInvariant k l C := by
  letI := footballGaugeResidualAction k l C
  let f : ContinuousMap (footballGaugeDisk l C) (footballNorthInvariant k l C) :=
    ⟨footballNorthMap k l C hk,northMap_continuous k l C hk⟩
  have hq : Topology.IsQuotientMap (f : footballGaugeDisk l C → footballNorthInvariant k l C) :=
    (footballNorthMap_proper k l C hk hl).isClosedMap.isQuotientMap
      (northMap_continuous k l C hk) (northMap_surjective k l C hk hl hc hkl)
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker f)
      fun w v => (northMap_eq_iff k l C hk hl hc hkl w v).symm).trans
    (Topology.IsQuotientMap.homeomorph (f := f) hq)

private abbrev globalInvariant (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    FootballQ k l C ≃ₜ FootballInvariantRange k l (-C/2) :=
  footballOrbitHomeomorphInvariantRange k l hk hl hkl (-C/2) (by linarith)

def footballNorthOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) : Set (FootballQ k l C) :=
  {q | (l : ℝ)*(globalInvariant k l C hk hl hc hkl q).val.1 < C}

theorem footballNorthOpen_isOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) : IsOpen (footballNorthOpen k l C hk hl hc hkl) :=
  isOpen_lt (continuous_const.mul (continuous_fst.comp
    (continuous_subtype_val.comp (globalInvariant k l C hk hl hc hkl).continuous))) continuous_const

theorem footballNorthOpen_mk_iff (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) (z : FootballLevel k l (-C/2)) :
    footballQ_mk k l C z ∈ footballNorthOpen k l C hk hl hc hkl ↔ z.val.1 ≠ 0 := by
  change (l : ℝ)*Complex.normSq z.val.2 < C ↔ z.val.1 ≠ 0
  have hh := z.property
  unfold footballMoment at hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · intro hv hn
    rw [hn,map_zero,mul_zero,zero_add] at hh
    linarith
  · intro hn
    linarith [mul_pos hkR (Complex.normSq_pos.mpr hn)]

/-- Homeomorphism to the actual open subset of the V377 orbit quotient. -/
def footballNorthDiskHomeomorphOrbitOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    letI := footballGaugeResidualAction k l C
    MulAction.orbitRel.Quotient (circleRoots k) (footballGaugeDisk l C) ≃ₜ
      footballNorthOpen k l C hk hl hc hkl :=
  (footballNorthDiskHomeomorphInvariant k l C hk hl hc hkl).trans
    (((globalInvariant k l C hk hl hc hkl).subtype
      (p := footballNorthOpen k l C hk hl hc hkl)
      (q := fun v => (l : ℝ)*v.val.1 < C) (fun _ => Iff.rfl)).symm)

theorem footballNorthDiskHomeomorphOrbitOpen_mk (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l)
    (w : footballGaugeDisk l C) :
    letI := footballGaugeResidualAction k l C
    (footballNorthDiskHomeomorphOrbitOpen k l C hk hl hc hkl
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (footballGaugeDisk l C)) w)).val =
        footballQ_mk k l C (footballNorthGaugeLevel k l C hk w) := by
  letI := footballGaugeResidualAction k l C
  let e := globalInvariant k l C hk hl hc hkl
  apply e.injective
  change e (e.symm (footballNorthMap k l C hk w).val) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem footballMoment_swap (k l : ℕ) (z : ℂ × ℂ) :
    footballMoment l k z.swap = footballMoment k l z := by
  simp only [footballMoment,Prod.fst_swap,Prod.snd_swap,add_comm]

def footballLevelSwap (k l : ℕ) (C : ℝ) :
    FootballLevel k l (-C/2) ≃ₜ FootballLevel l k (-C/2) where
  toFun z := ⟨z.val.swap, (footballMoment_swap k l z.val).trans z.property⟩
  invFun z := ⟨z.val.swap, (footballMoment_swap l k z.val).trans z.property⟩
  left_inv z := Subtype.ext (Prod.swap_swap z.val)
  right_inv z := Subtype.ext (Prod.swap_swap z.val)
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _

def footballQSwap (k l : ℕ) (C : ℝ) : FootballQ k l C ≃ₜ FootballQ l k C := by
  let s₁ := @MulAction.orbitRel Circle (FootballLevel k l (-C/2)) _ (footballLevelAction k l (-C/2))
  let s₂ := @MulAction.orbitRel Circle (FootballLevel l k (-C/2)) _ (footballLevelAction l k (-C/2))
  change Quotient s₁ ≃ₜ Quotient s₂
  refine Homeomorph.Quotient.congr (footballLevelSwap k l C) ?_
  intro u v
  change (∃ g : Circle, (footballLevelAction k l (-C/2)).smul g v = u) ↔
    (∃ g : Circle, (footballLevelAction l k (-C/2)).smul g (footballLevelSwap k l C v) =
      footballLevelSwap k l C u)
  have he (g : Circle) :
      footballLevelSwap k l C ((footballLevelAction k l (-C/2)).smul g v) =
        (footballLevelAction l k (-C/2)).smul g (footballLevelSwap k l C v) := rfl
  exact ⟨fun ⟨g,h⟩ => ⟨g, (he g).symm.trans (congrArg (footballLevelSwap k l C) h)⟩,
    fun ⟨g,h⟩ => ⟨g,(footballLevelSwap k l C).injective ((he g).trans h)⟩⟩

def footballSouthOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) : Set (FootballQ k l C) :=
  footballQSwap k l C ⁻¹' footballNorthOpen l k C hl hk hc hkl.symm

theorem footballSouthOpen_isOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) : IsOpen (footballSouthOpen k l C hk hl hc hkl) :=
  (footballNorthOpen_isOpen l k C hl hk hc hkl.symm).preimage (footballQSwap k l C).continuous

theorem footballSouthOpen_mk_iff (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) (z : FootballLevel k l (-C/2)) :
    footballQ_mk k l C z ∈ footballSouthOpen k l C hk hl hc hkl ↔ z.val.2 ≠ 0 :=
  footballNorthOpen_mk_iff l k C hl hk hc hkl.symm (footballLevelSwap k l C z)

def footballSouthDiskHomeomorphOrbitOpen (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    letI := footballGaugeResidualAction l k C
    MulAction.orbitRel.Quotient (circleRoots l) (footballGaugeDisk k C) ≃ₜ
      footballSouthOpen k l C hk hl hc hkl :=
  (footballNorthDiskHomeomorphOrbitOpen l k C hl hk hc hkl.symm).trans
    (((footballQSwap k l C).subtype
      (p := footballSouthOpen k l C hk hl hc hkl)
      (q := footballNorthOpen l k C hl hk hc hkl.symm) (fun _ => Iff.rfl)).symm)

theorem footballSouthDiskHomeomorphOrbitOpen_mk (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l)
    (w : footballGaugeDisk k C) :
    letI := footballGaugeResidualAction l k C
    (footballSouthDiskHomeomorphOrbitOpen k l C hk hl hc hkl
      (Quotient.mk (MulAction.orbitRel (circleRoots l) (footballGaugeDisk k C)) w)).val =
        footballQ_mk k l C ((footballLevelSwap k l C).symm (footballNorthGaugeLevel l k C hl w)) := by
  letI := footballGaugeResidualAction l k C
  change (footballQSwap k l C).symm
      (footballNorthDiskHomeomorphOrbitOpen l k C hl hk hc hkl.symm
        (Quotient.mk (MulAction.orbitRel (circleRoots l) (footballGaugeDisk k C)) w)).val = _
  rw [footballNorthDiskHomeomorphOrbitOpen_mk l k C hl hk hc hkl.symm w]
  rfl

theorem footballGaugeOpens_cover (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < C) (hkl : k.Coprime l) :
    footballNorthOpen k l C hk hl hc hkl ∪ footballSouthOpen k l C hk hl hc hkl = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ z =>
    change footballQ_mk k l C z ∈ footballNorthOpen k l C hk hl hc hkl ∨
      footballQ_mk k l C z ∈ footballSouthOpen k l C hk hl hc hkl
    rw [footballNorthOpen_mk_iff,footballSouthOpen_mk_iff]
    by_cases h : z.val.1 = 0
    · right
      intro hh
      have he := z.property
      unfold footballMoment at he
      rw [h,hh,map_zero,mul_zero,mul_zero,add_zero] at he
      linarith
    · exact Or.inl h

/-- The two subsets are exactly the quotient images of the two actual
saturated coordinate opens, not only abstract homeomorphic subsets. -/
theorem footballGaugeOpens_eq_images (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l) :
    footballNorthOpen k l C hk hl hc hkl =
      footballQ_mk k l C '' {z | z.val.1 ≠ 0} ∧
    footballSouthOpen k l C hk hl hc hkl =
      footballQ_mk k l C '' {z | z.val.2 ≠ 0} := by
  constructor
  · ext q
    induction q using Quotient.inductionOn with
    | _ z =>
      change footballQ_mk k l C z ∈ _ ↔ _
      constructor
      · intro hz
        exact ⟨z,(footballNorthOpen_mk_iff k l C hk hl hc hkl z).mp hz,rfl⟩
      · rintro ⟨a,ha,e⟩
        change footballQ_mk k l C a = footballQ_mk k l C z at e
        rw [← e]
        exact (footballNorthOpen_mk_iff k l C hk hl hc hkl a).mpr ha
  · ext q
    induction q using Quotient.inductionOn with
    | _ z =>
      change footballQ_mk k l C z ∈ _ ↔ _
      constructor
      · intro hz
        exact ⟨z,(footballSouthOpen_mk_iff k l C hk hl hc hkl z).mp hz,rfl⟩
      · rintro ⟨a,ha,e⟩
        change footballQ_mk k l C a = footballQ_mk k l C z at e
        rw [← e]
        exact (footballSouthOpen_mk_iff k l C hk hl hc hkl a).mpr ha

#print axioms footballGaugeOpens_eq_images
#print axioms footballNorthDiskHomeomorphOrbitOpen_mk
#print axioms footballQSwap
#print axioms footballSouthOpen_isOpen
#print axioms footballSouthOpen_mk_iff
#print axioms footballSouthDiskHomeomorphOrbitOpen
#print axioms footballSouthDiskHomeomorphOrbitOpen_mk
#print axioms footballGaugeOpens_cover
#print axioms footballNorthGauge_hits
#print axioms footballNorthGauge_orbit_iff
#print axioms footballNorthMap_proper
#print axioms footballNorthOpen_isOpen
#print axioms footballNorthOpen_mk_iff
#print axioms footballNorthDiskHomeomorphOrbitOpen
end CannasHarness.Smooth.Ch24Football
