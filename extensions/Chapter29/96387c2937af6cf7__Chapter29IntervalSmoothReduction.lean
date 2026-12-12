import CannasHarness.Chapter29IntervalRegularEnergyLevel

/-!
# Intrinsic smooth reduction for the actual two-coordinate interval level

The native regular-energy-fiber atlas is the inherited embedded atlas on
exactly the original zero level, related by the identity on C² coordinates.
Phase-angle parametrizations and the actual circle quotient projection
are smooth in these independently constructed native atlases.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalSmoothReduction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalFullProductPullback
open CannasHarness.Chapter29IntervalRegularEnergyLevel

def angleEnergyPoint {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) : EnergyLevel a b :=
  ⟨angleParam hab i x,(mem_originalLevel_iff_energy a b _).mp (angleParam_mem hab i x)⟩

def energyQuotient (a b : ℝ) (p : EnergyLevel a b) : OrbitQuotient a b :=
  Quotient.mk (circleSetoid a b) ((levelEnergyHomeomorph a b).symm p)

@[simp] theorem angleEnergyPoint_val {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    (angleEnergyPoint hab i x).val = angleParam hab i x := rfl

@[simp] theorem energyQuotient_angleEnergyPoint {a b : ℝ} (hab : a < b)
    (i : Fin 2) (x : AngleModel) :
    energyQuotient a b (angleEnergyPoint hab i x) = angleQuotient hab i x := rfl

theorem continuous_energyQuotient (a b : ℝ) : Continuous (energyQuotient a b) :=
  continuous_quotient_mk'.comp (levelEnergyHomeomorph a b).symm.continuous

theorem energyQuotient_eq_chart {a b : ℝ} (hab : a < b) (i : Fin 2)
    (p : EnergyLevel a b) (hp : p.val i ≠ 0) :
    energyQuotient a b p = (orbitChart hab i).symm (p.val (other i)/p.val i) := by
  exact ((orbitChart hab i).left_inv
    ((orbitChart_mk_mem_source_iff hab i ((levelEnergyHomeomorph a b).symm p)).mpr hp)).symm

theorem energyLevel_coordinate_cover {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    ∃ i : Fin 2, p.val i ≠ 0 :=
  intervalZeroLevel_exists_coordinate_ne_zero hab
    ((mem_originalLevel_iff_energy a b p.val).mpr p.property)

theorem angleEnergyPoint_covers {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    ∃ (i : Fin 2) (x : AngleModel), angleEnergyPoint hab i x = p := by
  obtain ⟨i,hi⟩ := energyLevel_coordinate_cover hab p
  let q : LevelPatch a b i := ⟨(levelEnergyHomeomorph a b).symm p,hi⟩
  obtain ⟨x,hx⟩ := angleParam_covers_patch hab i q
  exact ⟨i,x,Subtype.ext hx⟩

theorem anglePhase_ne_zero (x : AngleModel) : anglePhase x ≠ 0 :=
  Circle.coe_ne_zero _

theorem angleParam_self_ne_zero {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    angleParam hab i x i ≠ 0 := by
  change anglePhase x * (normalizedSlice hab i x.1).val i ≠ 0
  rw [normalizedSlice_self]
  exact mul_ne_zero (anglePhase_ne_zero x) (Complex.ofReal_ne_zero.mpr (scale_pos hab x.1).ne')

theorem angleParam_ratio {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    angleParam hab i x (other i)/angleParam hab i x i = x.1 := by
  change (anglePhase x * (normalizedSlice hab i x.1).val (other i))/
    (anglePhase x * (normalizedSlice hab i x.1).val i) = x.1
  rw [normalizedSlice_other,normalizedSlice_self]
  field_simp [anglePhase_ne_zero x,(Complex.ofReal_ne_zero.mpr (scale_pos hab x.1).ne')]

theorem angleParam_fderiv_ratio {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    (fderiv ℝ (fun z : C2 ↦ z (other i)/z i) (angleParam hab i x)).comp
      (fderiv ℝ (angleParam hab i) x) = ContinuousLinearMap.fst ℝ ℂ ℝ := by
  have hc (j : Fin 2) : DifferentiableAt ℝ (fun z : C2 ↦ z j) (angleParam hab i x) :=
    (show C2 →L[ℝ] ℂ from ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.differentiableAt
  have hr : DifferentiableAt ℝ (fun z : C2 ↦ z (other i)/z i) (angleParam hab i x) := by
    convert! (hc (other i)).mul ((hc i).inv (angleParam_self_ne_zero hab i x)) using 1
  have hh := fderiv_comp x hr (((contDiff_angleParam hab i).differentiable (by norm_num)) x)
  have he : (fun z : C2 ↦ z (other i)/z i) ∘ angleParam hab i = Prod.fst := by
    funext y
    exact angleParam_ratio hab i y
  rw [he,fderiv_fst] at hh
  exact hh.symm

/-- No nonzero base or phase tangent velocity is lost in the actual
C² phase parametrization. The angle remains globally periodic. -/
theorem angleParam_fderiv_injective {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    Function.Injective (fderiv ℝ (angleParam hab i) x) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro h hh
  have hh0 : fderiv ℝ (angleParam hab i) x h = 0 := hh
  have hbase : h.1 = 0 := by
    have hv := congrArg (fun L : AngleModel →L[ℝ] ℂ ↦ L h) (angleParam_fderiv_ratio hab i x)
    simpa [hh0] using hv.symm
  have hphase : h.2 = 0 := by
    have hv := congrFun hh0 i
    rw [angleParam_fderiv] at hv
    simp only [hbase,map_zero,zero_add,Pi.smul_apply,smul_eq_mul,normalizedSlice_self] at hv
    have he : (Complex.I*(h.2 : ℂ)) * (scale a b x.1 : ℂ) = 0 :=
      (mul_eq_zero.mp hv).resolve_left (anglePhase_ne_zero x)
    have ht : (h.2 : ℂ) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (Complex.ofReal_ne_zero.mpr (scale_pos hab x.1).ne'))).resolve_left Complex.I_ne_zero
    exact_mod_cast ht
  exact Prod.ext hbase hphase

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace EnergyModel (EnergyLevel a b) := energyLevelChartedSpace hab
local instance : IsManifold 𝓘(ℝ,EnergyModel) ∞ (EnergyLevel a b) := energyLevelIsManifold hab
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

theorem angleEnergyPoint_contMDiff (i : Fin 2) :
    ContMDiff 𝓘(ℝ,AngleModel) 𝓘(ℝ,EnergyModel) ∞ (angleEnergyPoint hab i) := by
  apply regularFiber_contMDiff_of_val (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab)
  exact (contDiff_angleParam hab i).contMDiff

theorem energyQuotient_contMDiff :
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,ℂ) ∞ (energyQuotient a b) := by
  intro p
  obtain ⟨i,hi⟩ := energyLevel_coordinate_cover hab p
  have hinc := energyLevelInclusion_contMDiff hab
  have hc (j : Fin 2) : ContDiffAt ℝ ∞ (fun z : C2 ↦ z j) p.val :=
    (show C2 →L[ℝ] ℂ from ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffAt
  have hr0 : ContDiffAt ℝ ∞ (fun z : C2 ↦ z (other i)/z i) p.val := by
    simpa only [div_eq_mul_inv] using (hc (other i)).mul ((hc i).inv hi)
  have hr := hr0.contMDiffAt.comp p hinc.contMDiffAt
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hinv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (orbitChart hab i).symm := by
    intro z
    exact contMDiffAt_symm_of_mem_maximalAtlas he (by simp)
  apply (hinv.contMDiffAt.comp p hr).congr_of_eventuallyEq
  have hopen : IsOpen {q : EnergyLevel a b | q.val i ≠ 0} :=
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  filter_upwards [hopen.mem_nhds hi] with q hq
  exact energyQuotient_eq_chart hab i q hq

/-- Native lift into the independently installed regular-fiber atlas. -/
theorem angleEnergyPoint_mfderiv_injective (i : Fin 2) (x : AngleModel) :
    Function.Injective (mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,EnergyModel) (angleEnergyPoint hab i) x) := by
  have hj := energyLevelInclusion_contMDiff hab
  have hf := angleEnergyPoint_contMDiff (a := a) (b := b) i
  have hc := mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have he : (Subtype.val : EnergyLevel a b → C2) ∘ angleEnergyPoint hab i = angleParam hab i := rfl
  rw [he,mfderiv_eq_fderiv] at hc
  intro u v huv
  apply angleParam_fderiv_injective hab i x
  rw [hc]
  exact congrArg (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) (Subtype.val : EnergyLevel a b → C2)
    (angleEnergyPoint hab i x)) huv

/-- These are genuine full-dimensional local smooth parametrizations of
the 3-dimensional original embedded level, not only horizontal sections. -/
theorem angleEnergyPoint_mfderiv_surjective (i : Fin 2) (x : AngleModel) :
    Function.Surjective (mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,EnergyModel) (angleEnergyPoint hab i) x) := by
  have hdim : Module.finrank ℝ AngleModel = Module.finrank ℝ EnergyModel := by
    simp [AngleModel,EnergyModel,C2,Module.finrank_prod,Module.finrank_pi_fintype,
      Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (angleEnergyPoint_mfderiv_injective i x)

/-- The global quotient form satisfies the genuine intrinsic reduction
identity on ALL tangent vectors of the independently constructed native
regular level, not just the slice-horizontal vectors or a product model. -/
theorem energyFullReduction_value (p : EnergyLevel a b)
    (u v : TangentSpace 𝓘(ℝ,EnergyModel) p) :
    (Form.pullback (E := EnergyModel) (M := EnergyLevel a b) (energyQuotient a b)
      (actualQuotientSymplecticForm hab).form p) ![u,v] =
    (Form.pullback (E := EnergyModel) (M := EnergyLevel a b)
      (Subtype.val : EnergyLevel a b → C2) ambientDifferentialForm p) ![u,v] := by
  obtain ⟨i,x,rfl⟩ := angleEnergyPoint_covers hab p
  obtain ⟨h,rfl⟩ := angleEnergyPoint_mfderiv_surjective (a := a) (b := b) i x u
  obtain ⟨k,rfl⟩ := angleEnergyPoint_mfderiv_surjective (a := a) (b := b) i x v
  have hf := angleEnergyPoint_contMDiff (a := a) (b := b) i
  have hq := energyQuotient_contMDiff (a := a) (b := b)
  have hj := energyLevelInclusion_contMDiff hab
  have hqchain : mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,ℂ) (angleQuotient hab i) x =
      (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,ℂ) (energyQuotient a b) (angleEnergyPoint hab i x)).comp
        (mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,EnergyModel) (angleEnergyPoint hab i) x) := by
    convert! mfderiv_comp x (hq.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) using 1
  have hjchain : fderiv ℝ (angleParam hab i) x =
      (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) (Subtype.val : EnergyLevel a b → C2)
        (angleEnergyPoint hab i x)).comp
        (mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,EnergyModel) (angleEnergyPoint hab i) x) := by
    rw [← mfderiv_eq_fderiv]
    convert! mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) using 1
  have hprod := quotientProductPullback_value hab i x h k
  unfold Form.pullback at hprod ⊢
  rw [hqchain,hjchain] at hprod
  convert! hprod using 1

/-- Full p*Ω = j*ω₀ as equality of native differential forms on the actual
regular embedded zero level (energy-equality presentation). -/
theorem energyFullReduction_identity :
    Form.pullback (E := EnergyModel) (M := EnergyLevel a b) (energyQuotient a b)
      (actualQuotientSymplecticForm hab).form =
    Form.pullback (E := EnergyModel) (M := EnergyLevel a b)
      (Subtype.val : EnergyLevel a b → C2) ambientDifferentialForm := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact energyFullReduction_value p (v 0) (v 1)

end Native
/-- Explicit-assumption public entry point, with no supplied reduction
identity or supplied smooth projection. All atlases and Ω are actual. -/
theorem actualEnergyLevelReduction_identity {a b : ℝ} (hab : a < b) :
    letI := energyLevelChartedSpace hab
    letI := energyLevelIsManifold hab
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    Form.pullback (E := EnergyModel) (M := EnergyLevel a b) (energyQuotient a b)
      (actualQuotientSymplecticForm hab).form =
    Form.pullback (E := EnergyModel) (M := EnergyLevel a b)
      (Subtype.val : EnergyLevel a b → C2) ambientDifferentialForm := by
  letI : Fact (a < b) := ⟨hab⟩
  exact energyFullReduction_identity

end CannasHarness.Chapter29IntervalSmoothReduction
