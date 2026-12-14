import CannasHarness.Chapter30ActualCoisotropicSharedEmbeddingJet
import CannasHarness.Chapter30ActualEquivariantCoisotropicLinearExtension
import Mathlib.LinearAlgebra.Alternating.Curry

/-! Instantiate the verified linear equivariant correction on both
literal tangent fibres at one point of a shared equivariantly embedded
manifold. Actual native pullback equality supplies the mixed common
restriction. Neither a smooth family of comparisons over Z nor a
comparison of open neighborhoods is proved here. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFixedFibreJet
open CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

section Bilin
variable {E M W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
local notation "IM" => 𝓘(ℝ,E)
local notation "IZ" => 𝓘(ℝ,W)

private def unaryEvaluation : (E [⋀^Fin 1]→ₗ[ℝ]ℝ) →ₗ[ℝ] Module.Dual ℝ E where
  toFun a := a.toMultilinearMap.toLinearMap 0 0
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

/-- The original ordered two-slot tensor as an ordinary bilinear
map, here using the actual stock alternating curry and unary slot. -/
def actualNativeFibreBilin (om : Form E M 2) (p : M) : LinearMap.BilinForm ℝ E :=
  unaryEvaluation.comp (om p).toAlternatingMap.curryLeft

@[simp] theorem actual_nativeFibreBilin_eval (om : Form E M 2) (p : M) (u v : E) :
    actualNativeFibreBilin om p u v = Form.eval₂ om p u v := by
  have h : Function.update (0 : Fin 1→E) 0 v = ![v] := by
    funext i
    fin_cases i
    simp [Function.update]
  change (om p).toAlternatingMap.curryLeft u (Function.update (0 : Fin 1→E) 0 v) = _
  rw [h,AlternatingMap.curryLeft_apply_apply]
  rfl

theorem actual_nativeFibreBilin_alt (om : Form E M 2) (p : M) :
    (actualNativeFibreBilin om p).IsAlt := by
  intro u
  rw [actual_nativeFibreBilin_eval]
  exact (om p).map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by decide)

theorem actual_nativeFibreBilin_nondegenerate (om : Form E M 2) (hω : Form.IsNondegenerate om)
    (p : M) : (actualNativeFibreBilin om p).Nondegenerate := by
  let B := actualNativeFibreBilin om p
  have hA : B.IsAlt := actual_nativeFibreBilin_alt om p
  have hl (u : E) (hu : ∀ v, B u v = 0) : u = 0 :=
    hω p u (fun v ↦ (actual_nativeFibreBilin_eval om p u v).symm.trans (hu v))
  refine ⟨hl,fun u hu ↦ hl u (fun v ↦ ?_)⟩
  rw [← hA.neg_eq v u,hu v,neg_zero]

/-- The literal ambient pullback sends both actual tangent slots
by the manifold derivative of the original embedding. -/
theorem actual_original_pullbackFibre_eval (f : Z→M) (om : Form E M 2) (z : Z) (v w : W) :
    Form.eval₂ (Form.pullback (E:=W) (F:=E) f om) z v w =
      Form.eval₂ om (f z) ((mfderiv IZ IM f z : W→L[ℝ]E) v) ((mfderiv IZ IM f z : W→L[ℝ]E) w) := by
  let d : W→L[ℝ]E := mfderiv IZ IM f z
  change om (f z) (fun i ↦ d (![v,w] i)) = om (f z) ![d v,d w]
  apply congrArg (om (f z))
  funext i
  fin_cases i <;> rfl

end Bilin

section Native
variable {D G W E F Z M N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem actual_bookSharedStabilizer_preserves_original_fibre
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (f : Z→M) (he : ∀ g z, f (a.action g z) = b.action g (f z))
    (om : SymplecticForm E M) (hω : b.IsSymplectic om) (z : Z)
    (h : a.stabilizer z) (v w : E) :
    actualNativeFibreBilin om.form (f z)
      (actualBookAmbientRepOnSharedStabilizer a b f he z h v)
      (actualBookAmbientRepOnSharedStabilizer a b f he z h w) =
      actualNativeFibreBilin om.form (f z) v w := by
  have hfix : b.action h.val (f z) = f z := (he h.val z).symm.trans (congrArg f h.property)
  have hp := congrArg (fun η : Form E M 2 ↦ Form.eval₂ η (f z) v w) (hω h.val)
  have hpb := actual_original_pullbackFibre_eval (b.action h.val) om.form (f z) v w
  let d : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (b.action h.val) (f z)
  have heval : Form.eval₂ om.form (f z) (d v) (d w) = Form.eval₂ om.form (f z) v w :=
    (congrArg (fun x : M ↦ Form.eval₂ om.form x (d v) (d w)) hfix).symm.trans (hpb.symm.trans hp)
  have hrep (q : E) : actualBookAmbientRepOnSharedStabilizer a b f he z h q = d q :=
    actual_bookAmbientRepOnSharedStabilizer_apply a b f he z h q
  simp only [hrep,actual_nativeFibreBilin_eval]
  exact heval

variable [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,D) ∞ G]
  [T2Space G] [T2Space Z] [IsTopologicalGroup G] [CompactSpace G]

local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- The actual original pointwise first-jet comparison at z on the
literal compact stabilizer of the common marked point. Both immersed
tangent injections, both ambient actions and both form evaluations
are the original manifold derivatives and tensors. -/
theorem exists_actual_original_coisotropic_stabilizer_firstJet
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : Z→M) (i₁ : Z→N)
    (hi₀ : IsSmoothEmbedding (E:=E) (F:=W) i₀)
    (hi₁ : IsSmoothEmbedding (E:=F) (F:=W) i₁)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hPres₀ : b₀.IsSymplectic ω₀) (hPres₁ : b₁.IsSymplectic ω₁)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form)
    (z : Z)
    (hc : ∀ v : E, (∀ t : W, Form.eval₂ ω₀.form (i₀ z) v ((mfderiv IZ IM i₀ z : W→L[ℝ]E) t) = 0) →
      ∃ t : W, (mfderiv IZ IM i₀ z : W→L[ℝ]E) t = v)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : E≃L[ℝ]F,
      (∀ t : W, e ((mfderiv IZ IM i₀ z : W→L[ℝ]E) t) = (mfderiv IZ IN i₁ z : W→L[ℝ]F) t) ∧
      (∀ v w : E, Form.eval₂ ω₁.form (i₁ z) (e v) (e w) = Form.eval₂ ω₀.form (i₀ z) v w) ∧
      ∀ (h : a.stabilizer z) (v : E),
        e ((mfderiv IM IM (b₀.action h.val) (i₀ z) : E→L[ℝ]E) v) =
          (mfderiv IN IN (b₁.action h.val) (i₁ z) : F→L[ℝ]F) (e v) := by
  letI : CompactSpace (a.stabilizer z) :=
    isCompact_iff_compactSpace.mp (actual_bookStabilizer_compact a z)
  letI : MeasurableSpace (a.stabilizer z) := borel _
  letI : BorelSpace (a.stabilizer z) := ⟨rfl⟩
  let A := actualNativeFibreBilin ω₀.form (i₀ z)
  let B := actualNativeFibreBilin ω₁.form (i₁ z)
  let j₀ : W→ₗ[ℝ]E := (mfderiv IZ IM i₀ z : W→L[ℝ]E).toLinearMap
  let j₁ : W→ₗ[ℝ]F := (mfderiv IZ IN i₁ z : W→L[ℝ]F).toLinearMap
  let R₀ := actualBookAmbientRepOnSharedStabilizer a b₀ i₀ he₀ z
  let R₁ := actualBookAmbientRepOnSharedStabilizer a b₁ i₁ he₁ z
  let R := actualBookStabilizerFibreRep a z
  have n₀ (g : a.stabilizer z) (t : W) : R₀ g (j₀ t) = j₀ (R g t) :=
    (actual_bookEquivariantEmbedding_sharedJet_natural a b₀ i₀ hi₀.1.1 he₀ z g t).symm
  have n₁ (g : a.stabilizer z) (t : W) : R₁ g (j₁ t) = j₁ (R g t) :=
    (actual_bookEquivariantEmbedding_sharedJet_natural a b₁ i₁ hi₁.1.1 he₁ z g t).symm
  have common (t u : W) : B (j₁ t) (j₁ u) = A (j₀ t) (j₀ u) := by
    change actualNativeFibreBilin ω₁.form (i₁ z) (j₁ t) (j₁ u) =
      actualNativeFibreBilin ω₀.form (i₀ z) (j₀ t) (j₀ u)
    rw [actual_nativeFibreBilin_eval,actual_nativeFibreBilin_eval]
    exact (actual_original_pullbackFibre_eval i₁ ω₁.form z t u).symm.trans
      ((congrArg (fun η : Form W Z 2 ↦ Form.eval₂ η z t u) hCommon.symm).trans
        (actual_original_pullbackFibre_eval i₀ ω₀.form z t u))
  have hC : actualCoisotropicTangentImage A j₀ := by
    intro v hv
    exact hc v (fun t ↦ (actual_nativeFibreBilin_eval ω₀.form (i₀ z) v (j₀ t)).symm.trans (hv t))
  obtain ⟨e,hj,hω,hg⟩ := exists_actual_equivariant_coisotropic_linear_extension A B j₀ j₁ R₀ R₁ R
    (actual_bookAmbientRepOnSharedStabilizer_continuous a b₀ i₀ he₀ z)
    (actual_bookAmbientRepOnSharedStabilizer_continuous a b₁ i₁ he₁ z)
    (hi₀.1.2 z) (hi₁.1.2 z) n₀ n₁
    (actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ z))
    (actual_nativeFibreBilin_nondegenerate ω₁.form ω₁.isSymplectic.2.2 (i₁ z))
    (actual_nativeFibreBilin_alt ω₀.form (i₀ z)) (actual_nativeFibreBilin_alt ω₁.form (i₁ z))
    (actual_bookSharedStabilizer_preserves_original_fibre a b₀ i₀ he₀ ω₀ hPres₀ z)
    (actual_bookSharedStabilizer_preserves_original_fibre a b₁ i₁ he₁ ω₁ hPres₁ z)
    hC common hDim
  refine ⟨e,hj,?_,?_⟩
  · intro v w
    simpa only [A,B,actual_nativeFibreBilin_eval] using hω v w
  · intro h v
    simpa only [R₀,R₁,actual_bookAmbientRepOnSharedStabilizer_apply] using hg h v

end Native

#print axioms actual_nativeFibreBilin_nondegenerate
#print axioms actual_bookSharedStabilizer_preserves_original_fibre
#print axioms exists_actual_original_coisotropic_stabilizer_firstJet
end CannasHarness.Smooth.Ch30ActualFixedFibreJet
