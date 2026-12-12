import CannasHarness.Chapter30ActualFlatVectorRadialHomotopy

/-! Actual radial relative primitive on the native vector product:
genuine exactness, whole ambient zero-fibre vanishing, horizontal
annihilation and covariance under the same true group action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {Y F Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  {r : ℝ}
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IP" => ModelWithCorners.prod IH 𝓘(ℝ,ℝ)

def actualNativeFlatVectorRelativePrimitive (η : Form (F×Y) N 2) : Form (F×Y) N 1 :=
  actualNativeGlobalHomotopyPrimitive actualNativeFlatVectorRadial η

/-- Pulling back along the actual zero homotopy endpoint yields
zero, from only the genuine zero-section tangential restriction. -/
theorem actual_native_flat_vector_radial_endpoint_pullback_zero
    (η : Form (F×Y) N 2) (t₀ : VA) (ht : (t₀:Y)=0)
    (hZero : ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) :
    Form.pullback (E:=F×Y) (fun p : N => actualNativeFlatVectorRadial (p,0)) η=0 := by
  let f : N→Z := Prod.fst
  let j : Z→N := actualNativeVectorZeroInclusion t₀
  have hf : ContMDiff IH IF ∞ f := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hj : ContMDiff IF IH ∞ j := actual_native_vector_zero_inclusion_smooth t₀
  have h : (fun p : N => actualNativeFlatVectorRadial (p,0))=j ∘ f :=
    funext (actual_native_flat_vector_radial_at_zero t₀ ht)
  have hJ : (Form.pullback (E:=F) j η)=0 := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro vs
    have hV : vs=![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
    nth_rw 1 [hV]
    change Form.eval₂ (actualNativeVectorZeroLevelForm η t₀) z (vs 0) (vs 1)=0
    rw [actual_native_vector_zero_level_form_eval]
    exact hZero z (vs 0) (vs 1)
  rw [h,←actual_native_differentiable_form_pullback_comp j f (hj.mdifferentiable (by simp))
    (hf.mdifferentiable (by simp)),hJ]
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y] [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance actualFlatVectorRelativePrimitiveManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IY) ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z VA
  rwa [modelWithCornersSelf_prod]

/-- True smooth exact actual radial integral, vanishing as a whole
ambient covector at each original zero moment point. -/
theorem actual_native_flat_vector_relative_primitive_exact
    (η : Form (F×Y) N 2) (hη : η.IsSmooth) (hC : η.IsClosed)
    (t₀ : VA) (ht : (t₀:Y)=0)
    (hZero : ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) :
    (actualNativeFlatVectorRelativePrimitive η).IsSmooth ∧
      Form.exteriorDerivative (actualNativeFlatVectorRelativePrimitive η)=η ∧
      ∀ z : Z, actualNativeFlatVectorRelativePrimitive η (z,t₀)=0 :=
  ⟨actual_native_global_homotopy_primitive_smooth actualNativeFlatVectorRadial η
      actual_native_flat_vector_radial_smooth hη,
    actual_native_global_homotopy_primitive_exterior actualNativeFlatVectorRadial
      actual_native_flat_vector_radial_smooth η hη hC actual_native_flat_vector_radial_at_one
      (actual_native_flat_vector_radial_endpoint_pullback_zero η t₀ ht hZero),
    fun z => actual_native_global_homotopy_fixed_integral_zero actualNativeFlatVectorRadial
      actual_native_flat_vector_radial_smooth η (z,t₀)
      (actual_native_flat_vector_radial_fixes_zero t₀ ht z)⟩

/-- The actual intrinsic primitive inherits annihilation of a true
level direction fixed by the radial map, not a new projection. -/
theorem actual_native_flat_vector_relative_primitive_horizontal
    (η : Form (F×Y) N 2) (hη : η.IsSmooth)
    (X : Z→F) (hHor : ∀ (p : N) (v : F×Y), Form.eval₂ η p (X p.1,0) v=0)
    (p : N) :
    Form.eval₁ (actualNativeFlatVectorRelativePrimitive η) p (X p.1,0)=0 := by
  let H : N×ℝ→N := actualNativeFlatVectorRadial
  let u : F×Y := (X p.1,0)
  let L := ContinuousAlternatingMap.apply ℝ (F×Y) ℝ ![u]
  have hInt : IntervalIntegrable (actualNativeHomotopyIntegrand H η p) volume 0 1 :=
    (actual_native_homotopy_integrand_time_continuous H η actual_native_flat_vector_radial_smooth hη p).intervalIntegrable 0 1
  have hV (s : ℝ) : actualNativeHomotopyIntegrand H η p s ![u]=0 := by
    let T : ((F×Y)×ℝ)→L[ℝ](F×Y) := mfderiv IP IH H (p,s)
    let Ω : (F×Y) [⋀^Fin 2]→L[ℝ]ℝ := η (H (p,s))
    have hD : T (u,0)=u := actual_native_flat_vector_radial_level_jet p s (X p.1)
    have hz : nativePairContraction Ω u (T (0,1))=0 :=
      (nativePairContraction_eval Ω u (T (0,1))).trans (hHor (H (p,s)) (T (0,1)))
    change (Ω.curryLeft (T (0,1))).compContinuousLinearMap
      (T.comp (ContinuousLinearMap.inl ℝ (F×Y) ℝ)) ![u]=0
    have hEq : (Ω.curryLeft (T (0,1))).compContinuousLinearMap
        (T.comp (ContinuousLinearMap.inl ℝ (F×Y) ℝ)) ![u]=Ω ![T (0,1),T (u,0)] := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [hEq,hD,←nativePairContraction_eval,nativePairContraction_swap,hz,neg_zero]
  change L (∫ s in (0:ℝ)..1,actualNativeHomotopyIntegrand H η p s)=0
  rw [←L.intervalIntegral_comp_comm hInt]
  change (∫ s in (0:ℝ)..1,actualNativeHomotopyIntegrand H η p s ![u])=0
  simp only [hV,intervalIntegral.integral_zero]

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

/-- The original action preserves the true radial integral itself. -/
theorem actual_native_flat_vector_relative_primitive_invariant
    (η : Form (F×Y) N 2) (hη : η.IsSmooth) (φ : SmoothAction D G F Z)
    (g : G) (hInv : Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) η=η) :
    Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g)
      (actualNativeFlatVectorRelativePrimitive η)=actualNativeFlatVectorRelativePrimitive η :=
  actual_native_global_homotopy_primitive_covariant actualNativeFlatVectorRadial
    actual_native_flat_vector_radial_smooth η hη (actualConstantClockAction φ g)
    (actual_constant_clock_action_contMDiff φ g) (actual_native_flat_vector_radial_commutes_clock_action φ g) hInv

#print axioms actual_native_flat_vector_radial_endpoint_pullback_zero
#print axioms actual_native_flat_vector_relative_primitive_exact
#print axioms actual_native_flat_vector_relative_primitive_horizontal
#print axioms actual_native_flat_vector_relative_primitive_invariant
end CannasHarness.Smooth.Ch30BookCircle
