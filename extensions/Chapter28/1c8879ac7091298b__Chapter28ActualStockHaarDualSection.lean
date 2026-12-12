import CannasHarness.Chapter28ActualStockAmbientHaarAverage
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory MeasureTheory.Measure
namespace CannasHarness.Chapter28ActualStockHaarDualSection
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {K E F:Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "T" => (K→Circle)
local instance stockMeasure : MeasurableSpace T := borel T
local instance stockBorel : BorelSpace T := ⟨rfl⟩

/-- The actual section value moved by the original native operator
and retained in the same actual invariant subspace. -/
def actualStockDualSectionLift (ρ:T→*(E→L[ℝ]E)) (Z:Submodule ℝ E)
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (s:F→ₗ[ℝ]Z) (f:F) (g:T) : Z :=
  ⟨ρ g (s f).val,hZ g (s f)⟩

private theorem actualStockDualSectionLift_integrable (ρ:T→*(E→L[ℝ]E))
    (hρ:Continuous (fun g:T↦ρ g)) (Z:Submodule ℝ E)
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (s:F→ₗ[ℝ]Z) (f:F) :
    Integrable (actualStockDualSectionLift ρ Z hZ s f) (actualStockAmbientProbabilityHaar K) := by
  have h₁ : Continuous (fun g:T↦ρ g (s f).val) := hρ.clm_apply continuous_const
  have h₂ : Continuous (actualStockDualSectionLift ρ Z hZ s f) :=
    h₁.subtype_mk (fun g↦hZ g (s f))
  exact h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (Z:Submodule ℝ E) [CompleteSpace Z]

/-- The section averaged against the actual normalized Haar
probability. The raw linear section need not be equivariant. -/
def actualStockAveragedDualSection (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (s:F→ₗ[ℝ]Z) : F→ₗ[ℝ]Z where
  toFun f := ∫g:T,actualStockDualSectionLift ρ Z hZ s f g ∂actualStockAmbientProbabilityHaar K
  map_add' f f' := by
    have h (g:T) : actualStockDualSectionLift ρ Z hZ s (f+f') g=
        actualStockDualSectionLift ρ Z hZ s f g+actualStockDualSectionLift ρ Z hZ s f' g := by
      apply Subtype.ext
      change ρ g (s (f+f')).val=ρ g (s f).val+ρ g (s f').val
      rw [map_add s]
      exact map_add (ρ g) _ _
    simp_rw [h]
    exact integral_add (actualStockDualSectionLift_integrable ρ hρ Z hZ s f)
      (actualStockDualSectionLift_integrable ρ hρ Z hZ s f')
  map_smul' t f := by
    have h (g:T) : actualStockDualSectionLift ρ Z hZ s (t • f) g=
        t • actualStockDualSectionLift ρ Z hZ s f g := by
      apply Subtype.ext
      change ρ g (s (t • f)).val=t • ρ g (s f).val
      rw [map_smul s]
      exact map_smul (ρ g) _ _
    simp_rw [RingHom.id_apply,h]
    exact integral_smul t (actualStockDualSectionLift ρ Z hZ s f)

theorem actualStockAveragedDualSection_preserves_rightInverse [CompleteSpace F]
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (s:F→ₗ[ℝ]Z) (A:Z→L[ℝ]F)
    (hA:∀(g:T)(z:Z),A ⟨ρ g z.val,hZ g z⟩=A z) (hs:∀f:F,A (s f)=f) (f:F) :
    A (actualStockAveragedDualSection Z ρ hρ hZ s f)=f := by
  let f₀ := actualStockDualSectionLift ρ Z hZ s f
  let μ := actualStockAmbientProbabilityHaar K
  have hi : Integrable f₀ μ := actualStockDualSectionLift_integrable ρ hρ Z hZ s f
  have he (g:T) : A (f₀ g)=f := (hA g (s f)).trans (hs f)
  change A (∫g:T,f₀ g ∂μ)=f
  rw [←A.integral_comp_comm hi]
  simp_rw [he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem actualStockAveragedDualSection_fixed [CompleteSpace E]
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (s:F→ₗ[ℝ]Z) (h:T) (f:F) :
    ρ h (actualStockAveragedDualSection Z ρ hρ hZ s f).val=
      (actualStockAveragedDualSection Z ρ hρ hZ s f).val := by
  let q : Z→L[ℝ]E := Z.subtypeL
  let f₀ := actualStockDualSectionLift ρ Z hZ s f
  let μ := actualStockAmbientProbabilityHaar K
  have hi : Integrable f₀ μ := actualStockDualSectionLift_integrable ρ hρ Z hZ s f
  have hMap (g:T) : ρ h (q (f₀ g))=q (f₀ (h*g)) := by
    change ρ h (ρ g (s f).val)=ρ (h*g) (s f).val
    rw [map_mul]
    rfl
  change ρ h (q (∫g:T,f₀ g ∂μ))=q (∫g:T,f₀ g ∂μ)
  calc
    ρ h (q (∫g:T,f₀ g ∂μ))=∫g:T,ρ h (q (f₀ g)) ∂μ := ((ρ h).comp q).integral_comp_comm hi |>.symm
    _=∫g:T,q (f₀ (h*g)) ∂μ := integral_congr_ae (Eventually.of_forall hMap)
    _=∫g:T,q (f₀ g) ∂μ := actualStockAmbientHaar_integral_mul_left (fun g:T↦q (f₀ g)) h
    _=q (∫g:T,f₀ g ∂μ) := q.integral_comp_comm hi

/-- A surjective invariant functional admits a true Haar-averaged
right inverse whose original ambient values are all pointwise
fixed. No invariant auxiliary choice is assumed. -/
theorem exists_actualStockAveragedDualRightInverse [CompleteSpace E] [CompleteSpace F]
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (hZ:∀(g:T)(z:Z),ρ g z.val∈Z) (A:Z→L[ℝ]F)
    (hSurj:Surjective A) (hA:∀(g:T)(z:Z),A ⟨ρ g z.val,hZ g z⟩=A z) :
    ∃s:F→ₗ[ℝ]Z,
      let S := actualStockAveragedDualSection Z ρ hρ hZ s
      (∀f:F,A (s f)=f) ∧ (∀f:F,A (S f)=f) ∧ ∀(g:T)(f:F),ρ g (S f).val=(S f).val := by
  obtain ⟨s,hs⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hSurj)
  have hR (f:F) : A (s f)=f := congrArg (fun B:F→ₗ[ℝ]F↦B f) hs
  exact ⟨s,hR,actualStockAveragedDualSection_preserves_rightInverse Z ρ hρ hZ s A hA hR,
    actualStockAveragedDualSection_fixed Z ρ hρ hZ s⟩

#print axioms actualStockAveragedDualSection_preserves_rightInverse
#print axioms actualStockAveragedDualSection_fixed
#print axioms exists_actualStockAveragedDualRightInverse
end CannasHarness.Chapter28ActualStockHaarDualSection
