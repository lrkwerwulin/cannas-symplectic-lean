import CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9200000
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.RawActualStockNativePeriodLatticeTransport
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "T" => (Fin 1→Circle)
local instance rawStockChart : ChartedSpace (CircleProductModel (Fin 1)) T :=
  standardCircleProductChartedSpace (Fin 1)

/-- Actual original stock plane action of winding two, with a genuine
nontrivial discrete stabilizer at the point 1. -/
def rawSquaredRotation : SmoothAction (CircleProductModel (Fin 1)) T ℂ ℂ where
  action g z := (g 0:ℂ)^2*z
  one z := by simp
  mul g h z := by
    change ((g 0*h 0:Circle):ℂ)^2*z=(g 0:ℂ)^2*((h 0:ℂ)^2*z)
    rw [Circle.coe_mul,mul_pow,mul_assoc]
  smooth := by
    have he : ContMDiff 𝓘(ℝ,CircleProductModel (Fin 1)) 𝓘(ℝ,ℂ) ∞
        (fun g : T↦(g 0:ℂ)) :=
      (ContinuousLinearMap.proj 0 : (Fin 1→ℂ)→L[ℝ]ℂ).contMDiff.comp
        (standardCircleProduct_complex_coe_contMDiff (Fin 1))
    have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1^2*z.2) :=
      (contDiff_fst.pow 2).mul contDiff_snd
    exact hm.contMDiff.comp ((he.comp contMDiff_fst).prodMk_space contMDiff_snd)

def rawStockHalfTurn : T := fun _↦Circle.exp Real.pi

/-- The full actual stabilizer has a nontrivial element. The native
kernel proof must not silently replace the subgroup with itself as a
connected manifold. -/
theorem rawSquaredRotation_halfTurn : rawStockHalfTurn∈rawSquaredRotation.stabilizer (1:ℂ) ∧
    rawStockHalfTurn≠1 := by
  constructor
  · change (Circle.exp Real.pi:ℂ)^2*1=1
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    norm_num
  · intro h
    have he : (Circle.exp Real.pi:ℂ)=1 := congrArg (fun g : T↦(g 0:ℂ)) h
    rw [Circle.coe_exp,Complex.exp_pi_mul_I] at he
    norm_num at he

/-- The same original nontrivial stabilizer contains no entire
nonzero real period line; quarter-turn disproves such a candidate. -/
theorem rawSquaredRotation_fullLine_zero :
    fullRealLineSpace (actualTorusClosedLift (rawSquaredRotation.stabilizer (1:ℂ)))=⊥ := by
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  funext j
  have hj : j=0 := Fin.eq_zero j
  subst j
  by_contra hn
  let t : ℝ := (4*v 0)⁻¹
  have hn' : v 0≠0 := hn
  have ht : t*v 0=(1/4:ℝ) := by
    have hc : 4*v 0≠0 := mul_ne_zero (by norm_num) hn'
    change (4*v 0)⁻¹*v 0=1/4
    calc
      _=(4*v 0)⁻¹*((4*v 0)*(1/4)) := by ring
      _=1/4 := by rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have hAngle : 2*Real.pi*(t*v 0)=Real.pi/2 := by rw [ht];ring
  have he : Circle.exp (Real.pi/2)*Circle.exp (Real.pi/2)=Circle.exp Real.pi := by
    rw [←Circle.exp_add,show Real.pi/2+Real.pi/2=Real.pi by ring]
  have he' : (Circle.exp (Real.pi/2):ℂ)^2=(-1:ℂ) := by
    calc
      _=((Circle.exp (Real.pi/2)*Circle.exp (Real.pi/2):Circle):ℂ) := by rw [Circle.coe_mul,pow_two]
      _=(Circle.exp Real.pi:ℂ) := congrArg (fun g : Circle↦(g:ℂ)) he
      _=-1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have h := (mem_fullRealLineSpace _ v).mp hv t
  change (Circle.exp (2*Real.pi*(t*v 0)):ℂ)^2*1=1 at h
  rw [hAngle,he'] at h
  norm_num at h

theorem rawSquaredRotation_actualOrbitKernel_zero :
    (actualOriginalStockOrbitJet rawSquaredRotation (1:ℂ)).ker=⊥ := by
  apply bot_unique
  intro u hu
  let C := actualOriginalStockStabilizerKernelEquiv rawSquaredRotation (1:ℂ)
  obtain ⟨v,hv⟩ := C.surjective ⟨u,hu⟩
  have hv₀ : v=0 := by
    apply Subtype.ext
    have h : (v.val : Fin 1→ℝ)∈(⊥ : Submodule ℝ (Fin 1→ℝ)) :=
      (le_of_eq rawSquaredRotation_fullLine_zero) v.property
    rwa [Submodule.mem_bot] at h
  rw [hv₀,map_zero] at hv
  have h := congrArg Subtype.val hv
  exact h.symm

/-- Genuine literal identity action provides a whole nonzero unit
period in the ORIGINAL native kernel, from the ambient integer 1. -/
def rawWholeStockFixed : SmoothAction (CircleProductModel (Fin 1)) T ℂ ℂ where
  action _ z := z
  one _ := rfl
  mul _ _ _ := rfl
  smooth := contMDiff_snd

theorem rawWholeStockFixed_actual_integer_return :
    ∃ b : actualOriginalStockNativePeriodLattice rawWholeStockFixed (0:ℂ),
      b.val.val=actualStockPeriodExponentialJet (fun _ : Fin 1↦(1:ℝ)) := by
  let Z := stockProperPeriodSubmodule
    (fullRealLineSpace (actualTorusClosedLift (rawWholeStockFixed.stabilizer (0:ℂ))))
  let z : Z := ⟨fun _↦1, (stockProperPeriodSubmodule_mem _ _).2 (by
    rw [mem_fullRealLineSpace]
    intro t
    rfl)⟩
  refine ⟨actualOriginalStockIntegralPeriodEquiv rawWholeStockFixed (0:ℂ) z,?_⟩
  rw [actualOriginalStockIntegralPeriodEquiv_native_val]
  apply congrArg actualStockPeriodExponentialJet
  funext i
  change ((1:ℤ):ℝ)=1
  norm_num

end CannasHarness.RawActualStockNativePeriodLatticeTransport

#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_periodization
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_zero
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_add
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_smooth
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_hasJet
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockOrbitJet
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockCircleLine_fixes_iff
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockStabilizer_fullLine_eq_comap_ker
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockStabilizerKernelEquiv
#print axioms CannasHarness.Chapter28ActualStockStabilizerNativeKernel.actualOriginalStockStabilizerKernelEquiv_val
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockNativeUnitReturnHom
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockNativePeriodLattice
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockNativePeriodLattice_mem
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockNativePeriodLattice_integerCoordinates
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntegralPeriodIntoNative
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntegralPeriodIntoNative_read
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntegralPeriodEquiv
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntegralPeriodEquiv_native_val
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntrinsicPeriodCurve_eq
#print axioms CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice.actualOriginalStockIntrinsicPeriodLattice_eq
#print axioms CannasHarness.RawActualStockNativePeriodLatticeTransport.rawSquaredRotation_halfTurn
#print axioms CannasHarness.RawActualStockNativePeriodLatticeTransport.rawSquaredRotation_fullLine_zero
#print axioms CannasHarness.RawActualStockNativePeriodLatticeTransport.rawSquaredRotation_actualOrbitKernel_zero
#print axioms CannasHarness.RawActualStockNativePeriodLatticeTransport.rawWholeStockFixed_actual_integer_return
