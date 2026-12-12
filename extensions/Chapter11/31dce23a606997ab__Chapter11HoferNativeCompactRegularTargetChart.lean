import CannasHarness.Chapter11HoferNativeBoundaryCommonChart

/-! The adapted matrix in the actual common chart is invertible at
each regular point and its inverse norm is bounded on a compact
regular block, assuming continuity of the genuine charted J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9900000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferChartAdaptedMatrix
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) : (P×P)→L[ℝ]F :=
  let D := nativeHoferChartDiskDerivative (E:=E) anchor ι height p
  D.coprod ((nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp D)

theorem actual_native_hofer_chart_adapted_matrix_identity
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (hp : ι p∈(extChartAt IE anchor).source) (hι : MDifferentiableAt IP IE ι p) (v : P×P) :
    let D : P→L[ℝ]F := mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p
    nativeHoferChartAdaptedMatrix α R J anchor ι height p v=
      nativeHoferTargetChartProduct (E:=E) anchor (ι p)
        (D v.1+(nativeCylindricalJAt α R J (ι p)) (D v.2)) := by
  let D : P→L[ℝ]F := mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p
  let C := nativeHoferChartedCylindricalJ α R J anchor (ι p)
  let B := nativeHoferTargetChartProduct (E:=E) anchor (ι p)
  let Dc := nativeHoferChartDiskDerivative (E:=E) anchor ι height p
  change Dc v.1+C (Dc v.2)=B (D v.1+(nativeCylindricalJAt α R J (ι p)) (D v.2))
  have h1 : Dc v.1=B (D v.1) := actual_native_hofer_chart_disk_derivative anchor ι height p v.1 hp hι
  have h2 : Dc v.2=B (D v.2) := actual_native_hofer_chart_disk_derivative anchor ι height p v.2 hp hι
  rw [h1,h2,show C (B (D v.2))=B (nativeCylindricalJAt α R J (ι p) (D v.2)) from
    actual_native_hofer_chart_conjugates_cylinder_J α R J anchor (ι p) hp (D v.2),map_add]

theorem actual_native_hofer_chart_adapted_continuousOn
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source) (hKU : K⊆U)
    (hJ : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K) :
    ContinuousOn (nativeHoferChartAdaptedMatrix α R J anchor ι height) K := by
  have hd := (actual_native_hofer_chart_disk_derivative_continuousOn anchor ι height hU hι hMaps).mono hKU
  exact hd.continuousLinearMapCoprod (hJ.clm_comp hd)

variable [FiniteDimensional ℝ E]

theorem actual_native_hofer_chart_adapted_bijective
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (hp : ι p∈(extChartAt IE anchor).source) (hι : MDifferentiableAt IP IE ι p)
    (hInj : Injective (mfderiv IP IE ι p))
    (hReg : ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0) :
    Bijective (nativeHoferChartAdaptedMatrix α R J anchor ι height p) := by
  let L := nativeHeightDiskTangent (E:=E) ι height p
  let C := nativeCylindricalJAt α R J (ι p)
  let B := nativeHoferTargetChartProduct (E:=E) anchor (ι p)
  let D : P→L[ℝ]F := mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height p
  have hBi : Injective B := (actual_native_hofer_chart_product_left_inverse anchor (ι p) hp).injective
  have hDi : Injective D := by
    intro v w heq
    have hn (z : P) : D z=(0,mfderiv IP IE ι p z) :=
      native_height_disk_lift_actual_derivative ι height p z hι
    rw [hn v,hn w] at heq
    exact hInj (congrArg Prod.snd heq)
  obtain ⟨e,hEval,_,_⟩ := actual_native_characteristic_adapted_tangent_frame he α R hR J hJ hJ₂ ι height p
    hι hInj hReg
  let d (v : P) : L := ⟨D v,LinearMap.mem_range.mpr ⟨v,rfl⟩⟩
  have hdi : Injective d := fun _ _ h=>hDi (congrArg (fun q : L=>(q:F)) h)
  have hA (v : P×P) : A v=B (e (d v.1,d v.2)) := by
    have hE : e (d v.1,d v.2)=D v.1+C (D v.2) := hEval (d v.1,d v.2)
    rw [hE]
    exact actual_native_hofer_chart_adapted_matrix_identity α R J anchor ι height p hp hι v
  have hAi : Injective A := by
    intro v w heq
    rw [hA,hA] at heq
    have hh := e.injective (hBi heq)
    exact Prod.ext (hdi (congrArg Prod.fst hh)) (hdi (congrArg Prod.snd hh))
  have hDim : Module.finrank ℝ (P×P)=Module.finrank ℝ F := by
    simp [CylinderModel,Module.finrank_prod,he]
  exact ⟨hAi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp
    (show Injective A.toLinearMap from hAi)⟩

/-- Quantitative on one real target chart: a single inverse-operator
bound for all of the actual coordinate matrices on the compact block.
Continuity is required only for the genuine conjugated J coefficients,
not for any family of chosen inverse coordinate maps. -/
theorem actual_native_hofer_compact_regular_chart_inverse_bound
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
    ∃ c : ℝ,0<c ∧ ∀ p∈K,
      (∀ w : P×P,c*‖w‖≤‖A p w‖) ∧
      ∃ e : (P×P)≃L[ℝ]F,e.toContinuousLinearMap=A p ∧ ‖e.symm.toContinuousLinearMap‖≤c⁻¹ := by
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
  have hKU : K⊆U := fun _ hp=>(hReg hp).1
  have hAc : ContinuousOn A K :=
    actual_native_hofer_chart_adapted_continuousOn α R J anchor ι height hU hι hMaps hKU hJc
  have hAB (p : P) (hp : p∈K) : Bijective (A p) := by
    have hpU := hKU hp
    exact actual_native_hofer_chart_adapted_bijective he α R hR J hJ hJ₂ anchor ι height p
      (hMaps hpU) (((hι p hpU).contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp))
      (hInj p hp) (hReg hp).2
  exact native_compact_continuous_actual_inverse_family_bound hK A hAc hAB

#print axioms actual_native_hofer_chart_adapted_matrix_identity
#print axioms actual_native_hofer_chart_adapted_continuousOn
#print axioms actual_native_hofer_chart_adapted_bijective
#print axioms actual_native_hofer_compact_regular_chart_inverse_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
