import CannasHarness.Chapter21ActualHW16OneOutlyingEigenvalue
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! The printed one-outlier orbit is homeomorphic to the actual Mathlib
projectivization with the quotient topology. The map is the explicit normalized
rank-one projection, not a transported quotient topology on a proxy type. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Topology
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
local notation "P" => Projectivization ℂ V
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

omit [Fintype ι] [DecidableEq ι] in
scoped instance hw16ProjectiveQuotientTopology : TopologicalSpace P :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ V)))
open scoped CannasHarness.Smooth.Ch21HW16

omit [Fintype ι] [DecidableEq ι] in
theorem hw16ProjectiveMk_isQuotientMap :
    IsQuotientMap (Projectivization.mk' ℂ : {v : V // v ≠ 0} → P) := isQuotientMap_quotient_mk'

omit [DecidableEq ι] in
theorem hw16ProjectiveVectorEntry_smooth (i : ι) :
    ContDiff ℝ ∞ (fun v : V => v i) :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℂ).contDiff

omit [DecidableEq ι] in
theorem hw16ProjectiveEnergy_complex_smooth :
    ContDiff ℝ ∞ (fun v : V => (hw16ProjectiveEnergy v : ℂ)) := by
  simp_rw [← hw16ProjectiveEnergy_dot,dotProduct]
  apply ContDiff.sum
  intro i _
  have hstar : ContDiff ℝ ∞ (fun v : V => star (v i)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp (hw16ProjectiveVectorEntry_smooth i)
  exact hstar.mul (hw16ProjectiveVectorEntry_smooth i)

omit [DecidableEq ι] in
theorem hw16RankOneProjection_smoothOffZero :
    ContDiffOn ℝ ∞ (hw16RankOneProjection : V → M) {v | v ≠ 0} := by
  let L : (ι → ι → ℂ) ≃L[ℝ] M := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : ContDiffOn ℝ ∞ (fun v : V => fun i j : ι =>
      (hw16ProjectiveEnergy v : ℂ)⁻¹ * (v i * star (v j))) {v | v ≠ 0} := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have henergy := (hw16ProjectiveEnergy_complex_smooth (ι:=ι)).contDiffOn.inv
      (fun v hv => Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne')
    have hstar : ContDiff ℝ ∞ (fun v : V => star (v j)) :=
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp (hw16ProjectiveVectorEntry_smooth j)
    exact henergy.mul (((hw16ProjectiveVectorEntry_smooth i : ContDiff ℝ ∞ (fun v : V => v i)).mul hstar).contDiffOn)
  exact L.contDiff.comp_contDiffOn h

theorem hw16OneOutlierAffineProjection_smoothOffZero (a b : ℝ) :
    ContDiffOn ℝ ∞ (hw16OneOutlierAffineProjection a b : V → H) {v | v ≠ 0} := by
  let Q : M →L[ℝ] H := selfAdjointPartL ℝ M
  let f : V → M := fun v => (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection v
  have hf : ContDiffOn ℝ ∞ f {v | v ≠ 0} := by
    change ContDiffOn ℝ ∞ ((fun _ : V => (b:ℂ) • (1:M)) +
      (fun _ : V => ((a-b : ℝ):ℂ)) • hw16RankOneProjection) {v | v ≠ 0}
    exact contDiffOn_const.add (contDiffOn_const.smul hw16RankOneProjection_smoothOffZero)
  apply (Q.contDiff.comp_contDiffOn hf).congr
  intro v _
  apply Subtype.ext
  change f v = (Q (f v) : M)
  exact (show IsSelfAdjoint (f v) from
    selfAdjoint.mem_iff.mp (hw16OneOutlierAffineProjection a b v).property).coe_selfAdjointPart_apply ℝ |>.symm

omit [DecidableEq ι] in
theorem hw16ProjectiveCompactSpace : CompactSpace P := by
  let S := Metric.sphere (0 : V) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn (v : S) : (v:V) ≠ 0 := by
    intro h
    have he := mem_sphere_zero_iff_norm.mp v.property
    rw [h,norm_zero] at he
    norm_num at he
  let g (v : S) : P := Projectivization.mk ℂ v (hn v)
  have hg : Continuous g := hw16ProjectiveMk_isQuotientMap.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hsurj : Function.Surjective g := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      let c : ℂ := (‖v‖⁻¹ : ℝ)
      have hm : ‖c • v‖ = 1 := by
        change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      let v' : S := ⟨c • v,mem_sphere_zero_iff_norm.mpr hm⟩
      exact ⟨v',(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,rfl⟩⟩
  exact ⟨by rw [← Set.range_eq_univ.mpr hsurj]; exact isCompact_range hg⟩

/-- The actual projective point maps to the affine projection of any nonzero
representative, lying in the literal one-outlier unitary orbit. -/
def hw16ProjectiveOneOutlierMap (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    P → MulAction.orbit U (hw16RealDiagonal (hw16OneOutlier i₀ a b)) :=
  Projectivization.lift
    (fun v => ⟨hw16OneOutlierAffineProjection a b (v:V),
      hw16OneOutlierAffineProjection_mem_orbit i₀ a b v v.property⟩)
    (fun v w c h => Subtype.ext ((hw16OneOutlierAffineProjection_eq_iff a b hab
      (v:V) (w:V) v.property w.property).mpr ⟨c,h⟩))

@[simp]
theorem hw16ProjectiveOneOutlierMap_mk (i₀ : ι) (a b : ℝ) (hab : a ≠ b)
    (v : V) (hv : v ≠ 0) :
    (hw16ProjectiveOneOutlierMap i₀ a b hab (Projectivization.mk ℂ v hv) : H) =
      hw16OneOutlierAffineProjection a b v := rfl

theorem hw16ProjectiveOneOutlierMap_bijective (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    Function.Bijective (hw16ProjectiveOneOutlierMap i₀ a b hab) := by
  constructor
  · intro p q hpq
    induction p using Projectivization.ind with
    | h v hv =>
      induction q using Projectivization.ind with
      | h w hw =>
        have h := congrArg (fun y : MulAction.orbit U (hw16RealDiagonal (hw16OneOutlier i₀ a b)) =>
          (y:H)) hpq
        rw [hw16ProjectiveOneOutlierMap_mk,hw16ProjectiveOneOutlierMap_mk] at h
        obtain ⟨c,hc⟩ := (hw16OneOutlierAffineProjection_eq_iff a b hab v w hv hw).mp h
        exact (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mpr ⟨c,hc.symm⟩
  · intro y
    obtain ⟨A,hA⟩ := y.property
    refine ⟨Projectivization.mk ℂ (hw16ActualUnitaryColumn A i₀)
      (hw16ActualUnitaryColumn_ne_zero A i₀),Subtype.ext ?_⟩
    rw [hw16ProjectiveOneOutlierMap_mk,← hw16OneOutlier_smul_eq_affineProjection]
    exact hA

theorem hw16ProjectiveOneOutlierMap_continuous (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    Continuous (hw16ProjectiveOneOutlierMap i₀ a b hab) := by
  apply hw16ProjectiveMk_isQuotientMap.continuous_iff.mpr
  apply Continuous.subtype_mk
  apply (hw16OneOutlierAffineProjection_smoothOffZero (ι:=ι) a b).continuousOn.comp_continuous
    continuous_subtype_val
  exact fun v => v.property

/-- HW16 (4), topological identification using the true quotient topology.
The next proof identifies the usual affine smooth atlas. -/
def homework16_4_oneOutlier_projectiveHomeomorph (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    P ≃ₜ MulAction.orbit U (hw16RealDiagonal (hw16OneOutlier i₀ a b)) := by
  letI : CompactSpace P := hw16ProjectiveCompactSpace
  let e := Equiv.ofBijective _ (hw16ProjectiveOneOutlierMap_bijective i₀ a b hab)
  have he : Continuous e := hw16ProjectiveOneOutlierMap_continuous i₀ a b hab
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

theorem homework16_4_oneOutlier_fixedSpectrumHomeomorph (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    Nonempty (P ≃ₜ hw16HermitianFixedSpectrum (hw16OneOutlier i₀ a b)) := by
  rw [homework16_1_fixedSpectrum_eq_actualUnitaryOrbit]
  exact ⟨homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab⟩

#print axioms hw16ProjectiveMk_isQuotientMap
#print axioms hw16RankOneProjection_smoothOffZero
#print axioms hw16ProjectiveCompactSpace
#print axioms hw16ProjectiveOneOutlierMap_bijective
#print axioms homework16_4_oneOutlier_fixedSpectrumHomeomorph
end CannasHarness.Smooth.Ch21HW16
