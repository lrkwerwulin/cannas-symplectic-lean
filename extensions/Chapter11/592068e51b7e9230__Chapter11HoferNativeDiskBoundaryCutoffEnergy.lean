import CannasHarness.Chapter11HoferNativeRoundDiskStokes
import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails

/-! The true disk cutoff energy equals the signed contact action
when the real height is constant on its actual boundary. Only
given smooth native disks; no Bishop family or curve extraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeDisk
open Ch11HoferEnergy Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Positive boundary orientation, using the true native derivative
with respect to the literal one-turn real parameter. -/
def nativeDiskSignedBoundaryAction (α : Form E M 1) (u : P→M) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Form.eval₁ α (u (nativeHoferCircle r t))
    (mfderiv IR IE (u∘nativeHoferCircle r) t (1:ℝ))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_hofer_disk_boundary_actual_column (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (r t : ℝ) (ht : nativeHoferCircle r t∈U) :
    mfderiv IR IE (u∘nativeHoferCircle r) t (1:ℝ)=
      mfderiv IP IE u (nativeHoferCircle r t) (nativeHoferCircleVelocity r t) := by
  let D : P→L[ℝ]E := mfderiv IP IE u (nativeHoferCircle r t)
  let L : ℝ→L[ℝ]ℝ := ContinuousLinearMap.id ℝ ℝ
  have hu' := ((hu _ ht).contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  have hT := native_hofer_circle_velocity_hasDerivAt r t
  have hD : (show ℝ→L[ℝ]E from mfderiv IR IE (u∘nativeHoferCircle r) t)=
      D.comp (L.smulRight (nativeHoferCircleVelocity r t)) :=
    (hu'.hasMFDerivAt.comp t hT.hasFDerivAt.hasMFDerivAt).mfderiv
  have h := congrArg (fun A : ℝ→L[ℝ]E=>A 1) hD
  change _=D ((L.smulRight (nativeHoferCircleVelocity r t)) 1) at h
  rw [ContinuousLinearMap.smulRight_apply,show L 1=(1:ℝ) from rfl,one_smul] at h
  exact h

theorem actual_native_disk_cutoff_real_stokes
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (b : ℝ) (hB : ∀ q : P,nativeHoferRadiusSq q=r^2→a q=b) (c : AdmissibleHoferCutoff) :
    IntegrableOn (actualHoferDensity α u a c.toFun) (nativeHoferRoundDisk r) volume ∧
      (∫ q in nativeHoferRoundDisk r,actualHoferDensity α u a c.toFun q ∂volume)=
        c.toFun b*nativeDiskSignedBoundaryAction α u r := by
  let B : PlaneOneCoefficients := actualCutoffPullback α u a c.toFun
  have hCont : ContDiffOn ℝ ∞ B U := by
    intro q hq
    have hF := actual_local_pullback_contDiffAt α hα u hU hu q hq
    have hC := c.smooth.contDiffAt.comp q ((ha q hq).contDiffAt (hU.mem_nhds hq))
    exact (hC.smul hF).contDiffWithinAt
  obtain ⟨hInt,hSt⟩ := actual_native_local_round_disk_stokes B hU hCont r hr hD
  refine ⟨hInt,hSt.trans ?_⟩
  unfold nativeHoferCircleOneFormIntegral nativeDiskSignedBoundaryAction
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have ht := hD (native_hofer_circle_in_closed_disk r t)
  change nativePlaneCoefficient (actualCutoffPullback α u a c.toFun) (nativeHoferCircleVelocity r t)
    (nativeHoferCircle r t)=_
  rw [actual_cutoff_plane_coefficient_eval α u a c.toFun (nativeHoferCircle r t)
      (nativeHoferCircleVelocity r t),hB _ (native_hofer_circle_radius_sq r t)]
  exact congrArg (fun v : E=>c.toFun b*Form.eval₁ α (u (nativeHoferCircle r t)) v)
    (native_hofer_disk_boundary_actual_column u hU hu r t ht).symm

private theorem native_disk_actual_cutoff_nonnegative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E)
    (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (r : ℝ) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hCR : ∀ q∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u q)) u a q)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (c : AdmissibleHoferCutoff) (q : P) (hq : q∈nativeHoferRoundDisk r) :
    0≤actualHoferDensity α u a c.toFun q := by
  have hq' := hD (native_hofer_round_disk_subset_closed r hq)
  exact actual_hofer_density_nonnegative α hα R hR (J (u q)) u hU hu a c.toFun q hq'
    (((ha q hq').contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp))
    (c.smooth.differentiable (by simp) (a q)) (hCR q hq) (c.lower _) (c.deriv_nonneg _) (hJ (u q))

theorem actual_native_disk_cutoff_mass_eq_weighted_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E)
    (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hCR : ∀ q∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u q)) u a q)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℝ) (hB : ∀ q : P,nativeHoferRadiusSq q=r^2→a q=b) (c : AdmissibleHoferCutoff) :
    (∫⁻ q in nativeHoferRoundDisk r,ENNReal.ofReal (actualHoferDensity α u a c.toFun q) ∂volume)=
      ENNReal.ofReal (c.toFun b*nativeDiskSignedBoundaryAction α u r) := by
  obtain ⟨hInt,hSt⟩ := actual_native_disk_cutoff_real_stokes α hα u a hU hu ha r hr hD b hB c
  have hNN : 0≤ᵐ[(volume:Measure P).restrict (nativeHoferRoundDisk r)] actualHoferDensity α u a c.toFun :=
    (ae_restrict_iff' (native_hofer_round_disk_isOpen r).measurableSet).mpr
      (Eventually.of_forall (native_disk_actual_cutoff_nonnegative α hα R hR J u a hU hu ha r hD hCR hJ c))
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hNN,hSt]

/-- Finite and exact whole-cutoff disk energy, without a supplied
energy budget or a supplied sign of the signed contact action. -/
theorem actual_native_disk_hofer_energy_eq_signed_boundary
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E)
    (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hCR : ∀ q∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u q)) u a q)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℝ) (hB : ∀ q : P,nativeHoferRadiusSq q=r^2→a q=b) :
    0≤nativeDiskSignedBoundaryAction α u r ∧
      actualOpenDomainHoferEnergy α u a (nativeHoferRoundDisk r)=
        ENNReal.ofReal (nativeDiskSignedBoundaryAction α u r) ∧
      actualOpenDomainHoferEnergy α u a (nativeHoferRoundDisk r)<(∞:ℝ≥0∞) := by
  let A := nativeDiskSignedBoundaryAction α u r
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  have hPos : 0≤∫ q in nativeHoferRoundDisk r,actualHoferDensity α u a unitHoferCutoff.toFun q ∂volume :=
    setIntegral_nonneg hm (native_disk_actual_cutoff_nonnegative α hα R hR J u a hU hu ha r hD hCR hJ unitHoferCutoff)
  rw [(actual_native_disk_cutoff_real_stokes α hα u a hU hu ha r hr hD b hB unitHoferCutoff).2] at hPos
  have hA : 0≤A := by simpa only [unitHoferCutoff,one_mul] using hPos
  let F (c : AdmissibleHoferCutoff) : ℝ≥0∞ :=
    ∫⁻ q in nativeHoferRoundDisk r,ENNReal.ofReal (actualHoferDensity α u a c.toFun q) ∂volume
  have hF (c : AdmissibleHoferCutoff) : F c=ENNReal.ofReal (c.toFun b*A) :=
    actual_native_disk_cutoff_mass_eq_weighted_action α hα R hR J u a hU hu ha r hr hD hCR hJ b hB c
  have hE : (⨆ c,F c)=ENNReal.ofReal A := by
    apply le_antisymm
    · apply iSup_le
      intro c
      rw [hF]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (c.upper b) hA).trans_eq (one_mul A))
    · have hOne : F unitHoferCutoff=ENNReal.ofReal A := by
        simpa only [unitHoferCutoff,one_mul] using hF unitHoferCutoff
      exact hOne.ge.trans (le_iSup F unitHoferCutoff)
  exact ⟨hA,hE,hE.le.trans_lt ENNReal.ofReal_lt_top⟩

#print axioms native_hofer_disk_boundary_actual_column
#print axioms actual_native_disk_cutoff_real_stokes
#print axioms actual_native_disk_cutoff_mass_eq_weighted_action
#print axioms actual_native_disk_hofer_energy_eq_signed_boundary
end CannasHarness.Smooth.Ch11HoferNativeDisk
