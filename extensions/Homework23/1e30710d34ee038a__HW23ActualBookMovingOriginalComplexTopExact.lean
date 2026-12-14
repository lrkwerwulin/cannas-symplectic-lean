import CannasHarness.HW23ActualBookMovingOriginalRealTopExact

/-! The literal ordinary top complex coefficient of the original closed
Cartan tensor restricts via the true open inclusion to an actual ordinary
complex exact form; both degree and complex coefficient are checked. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Cartan" => equivariant IM M
local notation "Forms" => invariantForms IM M
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "PureU[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeM[" act "]" => hw23StockCircle_time_smooth act
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
def hw23ActualCartanOrdinaryComplexComponent (j n : ℕ) :
    Cartan →ₗ[ℝ] (Forms ⊗[ℝ] ℂ) :=
  TensorProduct.map (hw23ActualFormGrade n) ((Polynomial.lcoeff ℂ j).restrictScalars ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
theorem hw23ActualCartanOrdinaryComplexComponent_parts (j n : ℕ) (q : Cartan) :
    hw23ActualCartanOrdinaryComplexComponent j n q =
      hw23ActualFormGrade n (hw23ActualCoeffWith j Complex.reLm q) ⊗ₜ[ℝ] (1:ℂ) +
      hw23ActualFormGrade n (hw23ActualCoeffWith j Complex.imLm q) ⊗ₜ[ℝ] Complex.I := by
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero,TensorProduct.zero_tmul,add_zero]
  | tmul a p =>
    rw [hw23ActualCartanOrdinaryComplexComponent,TensorProduct.map_tmul]
    simp only [hw23ActualCoeffWith_tmul,map_smul,TensorProduct.smul_tmul,← TensorProduct.tmul_add]
    change hw23ActualFormGrade n a ⊗ₜ[ℝ] p.coeff j =
      hw23ActualFormGrade n a ⊗ₜ[ℝ] ((p.coeff j).re • (1:ℂ) + (p.coeff j).im • Complex.I)
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  | add a b ha hb =>
    simp only [map_add,TensorProduct.add_tmul,ha,hb]
    abel

theorem hw23ActualBookMoving_originalComplexTop_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (q : Cartan) (hq : actualCartanDifferential M (TimeM[h]) q = 0) (n : ℕ)
    (hn : Module.finrank ℝ E = 2*(n+1)) :
    ∃ b : ((PureU[h]) (2*n+1) ⊗[ℝ] ℂ),
      TensorProduct.map ((Der[h]).comp ((PureU[h]) (2*n+1)).subtype) LinearMap.id b =
        TensorProduct.map (hw23ActualBookMovingRestrictForms h).toLinearMap LinearMap.id
          (hw23ActualCartanOrdinaryComplexComponent 0 (2*(n+1)) q) := by
  obtain ⟨br,hr⟩ := hw23ActualBookMoving_originalRealTop_exact h Complex.reLm q hq n hn
  obtain ⟨bi,hi⟩ := hw23ActualBookMoving_originalRealTop_exact h Complex.imLm q hq n hn
  refine ⟨br ⊗ₜ[ℝ] (1:ℂ) + bi ⊗ₜ[ℝ] Complex.I,?_⟩
  rw [hw23ActualCartanOrdinaryComplexComponent_parts]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, AlgHom.toLinearMap_apply, hr,hi]

omit [SecondCountableTopology M] in
theorem hw23ActualBookMoving_originalComplexTop_dim_zero
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (q : Cartan) (hn : Module.finrank ℝ E = 0) :
    TensorProduct.map (hw23ActualBookMovingRestrictForms h).toLinearMap LinearMap.id
      (hw23ActualCartanOrdinaryComplexComponent 0 0 q) = 0 := by
  rw [hw23ActualCartanOrdinaryComplexComponent_parts]
  simp only [map_add,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,
    hw23ActualBookMoving_originalTop_dim_zero h Complex.reLm q hn,
    hw23ActualBookMoving_originalTop_dim_zero h Complex.imLm q hn,TensorProduct.zero_tmul,add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private def ordinaryComplexRe : (Forms ⊗[ℝ] ℂ) →ₗ[ℝ] Forms :=
  (TensorProduct.rid ℝ Forms).toLinearMap.comp (TensorProduct.map LinearMap.id Complex.reLm)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem ordinaryComplexRe_tmul (a : Forms) (z : ℂ) :
    ordinaryComplexRe (a ⊗ₜ[ℝ] z) = z.re • a := by
  rw [ordinaryComplexRe,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul]
  rfl

/-- The exact book conclusion when its named real top form is embedded
in the complex Cartan expansion with constant polynomial coefficient. -/
theorem hw23ActualBookMoving_originalNamedRealTop_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (q : Cartan) (hq : actualCartanDifferential M (TimeM[h]) q = 0) (n : ℕ)
    (hn : Module.finrank ℝ E = 2*(n+1))
    (a : formDegree IM M Forms (2*(n+1)))
    (ha : hw23ActualCartanOrdinaryComplexComponent 0 (2*(n+1)) q = a.val ⊗ₜ[ℝ] (1:ℂ)) :
    ∃ b : (PureU[h]) (2*n+1), (Der[h]) b.val = hw23ActualBookMovingRestrictForms h a.val := by
  have he := congrArg ordinaryComplexRe ha
  rw [hw23ActualCartanOrdinaryComplexComponent_parts] at he
  simp only [map_add,ordinaryComplexRe_tmul,Complex.one_re,Complex.I_re,
    one_smul,zero_smul,add_zero] at he
  rw [← he]
  exact hw23ActualBookMoving_originalRealTop_exact h Complex.reLm q hq n hn

#print axioms hw23ActualCartanOrdinaryComplexComponent_parts
#print axioms hw23ActualBookMoving_originalComplexTop_exact
#print axioms hw23ActualBookMoving_originalComplexTop_dim_zero
#print axioms hw23ActualBookMoving_originalNamedRealTop_exact
end CannasHarness.HW23
