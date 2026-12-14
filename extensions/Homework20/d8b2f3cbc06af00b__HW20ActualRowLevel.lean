import CannasHarness.HW20ActualRowGram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! HW20(1), actual local ambient coordinates from the Hermitian Gram
differential, not from an externally supplied chart or quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowLevel

open CannasHarness.Smooth.HW20ActualRowGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

abbrev ActualRowGramKernel (A : R) := ↥((actualRowGramDerivative A).ker)

/-- The actual continuous projection onto the Gram kernel along the verified
normal splitting H↦HA/2. -/
def actualRowTangentProject (A : R) (hA : A * Aᴴ = (1 : S)) :
    R →L[ℝ] ActualRowGramKernel A := by
  let D := actualRowGramDerivative A
  let J := actualRowGramRightSplit A
  have h (B : R) : (ContinuousLinearMap.id ℝ R - J.comp D) B ∈ D.ker := by
    change D (B - J (D B)) = 0
    rw [map_sub,actualRowGramDerivative_rightInverse A hA (D B),sub_self]
  exact (ContinuousLinearMap.id ℝ R - J.comp D).codRestrict D.ker h

theorem actualRowTangentProject_coe (A : R) (hA : A * Aᴴ = (1 : S)) (B : R) :
    (actualRowTangentProject A hA B : R) =
      B - actualRowGramRightSplit A (actualRowGramDerivative A B) :=
  rfl

/-- This is an actual continuous linear equivalence to kernel × Hermitian
space. The inverse is addition of the verified normal split, not a choice. -/
def actualRowAmbientSplit (A : R) (hA : A * Aᴴ = (1 : S)) :
    R ≃L[ℝ] (ActualRowGramKernel A × H) := by
  let D := actualRowGramDerivative A
  let J := actualRowGramRightSplit A
  let P := actualRowTangentProject A hA
  let f := P.prod D
  have hDj : RightInverse J D := actualRowGramDerivative_rightInverse A hA
  refine
    { toLinearEquiv :=
        { toFun := f
          invFun := fun q ↦ (q.1 : R) + J q.2
          map_add' := f.map_add
          map_smul' := f.map_smul
          left_inv := ?_
          right_inv := ?_ }
      continuous_toFun := f.continuous
      continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
        (J.continuous.comp continuous_snd) }
  · intro B
    exact sub_add_cancel B (J (D B))
  · intro q
    have hq : D (q.1 : R) = 0 := q.1.property
    have hD : D ((q.1 : R) + J q.2) = q.2 := by
      rw [map_add,hq,hDj q.2,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (P ((q.1 : R) + J q.2) : R) = (q.1 : R)
      change (q.1 : R) + J q.2 - J (D ((q.1 : R) + J q.2)) = (q.1 : R)
      rw [hD,add_sub_cancel_right]
    · exact hD

theorem actualRowAmbientSplit_apply (A : R) (hA : A * Aᴴ = (1 : S)) (B : R) :
    actualRowAmbientSplit A hA B =
      (actualRowTangentProject A hA B,actualRowGramDerivative A B) :=
  rfl

theorem actualRowAmbientSplit_symm_apply (A : R) (hA : A * Aᴴ = (1 : S))
    (q : ActualRowGramKernel A × H) :
    (actualRowAmbientSplit A hA).symm q = (q.1 : R) + actualRowGramRightSplit A q.2 :=
  rfl

/-- Base coordinate is the genuine projected displacement. The normal
coordinate is exactly Gram(B)−Gram(A), which is Gram(B)−I at the level. -/
def actualRowAmbientCoordinates (A : R) (hA : A * Aᴴ = (1 : S))
    (B : R) : ActualRowGramKernel A × H :=
  (actualRowTangentProject A hA (B - A),actualRowGram B - actualRowGram A)

theorem actualRowAmbientCoordinates_center (A : R) (hA : A * Aᴴ = (1 : S)) :
    actualRowAmbientCoordinates A hA A = 0 := by
  unfold actualRowAmbientCoordinates
  rw [sub_self,map_zero,sub_self]
  rfl

theorem actualRowAmbientCoordinates_smooth (A : R) (hA : A * Aᴴ = (1 : S)) :
    ContDiff ℝ ∞ (actualRowAmbientCoordinates A hA) := by
  have h₁ : ContDiff ℝ ∞ (fun B : R ↦ actualRowTangentProject A hA (B - A)) :=
    (actualRowTangentProject A hA).contDiff.comp
      ((contDiff_id : ContDiff ℝ ∞ (id : R → R)).sub contDiff_const)
  have h₂ : ContDiff ℝ ∞ (fun B : R ↦ actualRowGram B - actualRowGram A) :=
    (actualRowGram_contDiff (ι := ι) (κ := κ)).sub contDiff_const
  exact h₁.prodMk h₂

theorem actualRowAmbientCoordinates_jet (A : R) (hA : A * Aᴴ = (1 : S)) :
    HasFDerivAt (actualRowAmbientCoordinates A hA) (actualRowAmbientSplit A hA).toContinuousLinearMap A := by
  let P := actualRowTangentProject A hA
  have h₁ : HasFDerivAt (fun B : R ↦ P (B - A)) P A := by
    let T : R → R := fun B ↦ B - A
    have hS : HasFDerivAt T (ContinuousLinearMap.id ℝ R) A :=
      (hasFDerivAt_id A).sub_const A
    have hP : HasFDerivAt (P : R → ActualRowGramKernel A) P (T A) := P.hasFDerivAt
    have h := HasFDerivAt.comp (f := T) (g := (P : R → ActualRowGramKernel A)) A hP hS
    rwa [ContinuousLinearMap.comp_id] at h
  have h₂ : HasFDerivAt (fun B : R ↦ actualRowGram B - actualRowGram A)
      (actualRowGramDerivative A) A :=
    (actualRowGram_hasFDerivAt A).sub_const _
  exact h₁.prodMk h₂

/-- Genuine open ambient chart at a point of the original rectangular level. -/
structure ActualRowAmbientChart (A : R) (hA : A * Aᴴ = (1 : S)) where
  chart : OpenPartialHomeomorph R (ActualRowGramKernel A × H)
  center_source : A ∈ chart.source
  formula : (chart : R → ActualRowGramKernel A × H) = actualRowAmbientCoordinates A hA
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : (ActualRowGramKernel A × H) → R) chart.target
  inverse_jet : HasFDerivAt (chart.symm : (ActualRowGramKernel A × H) → R)
    (actualRowAmbientSplit A hA).symm.toContinuousLinearMap 0

theorem actualRowAmbientChart_nonempty (A : R) (hA : A * Aᴴ = (1 : S)) :
    Nonempty (ActualRowAmbientChart A hA) := by
  let f := actualRowAmbientCoordinates A hA
  let L := actualRowAmbientSplit A hA
  have hf : ContDiff ℝ ∞ f := actualRowAmbientCoordinates_smooth A hA
  have hd : HasFDerivAt f L.toContinuousLinearMap A := actualRowAmbientCoordinates_jet A hA
  have ha : ContDiffAt ℝ ∞ f A := hf.contDiffAt
  let N := ha.toOpenPartialHomeomorph f hd (by simp)
  have hN : (N : R → ActualRowGramKernel A × H) = f := rfl
  have hAN : A ∈ N.source := ha.mem_toOpenPartialHomeomorph_source hd (by simp)
  let I : Set (R →L[ℝ] (ActualRowGramKernel A × H)) :=
    range ((↑) : (R ≃L[ℝ] (ActualRowGramKernel A × H)) → _)
  have hI : IsOpen I := ContinuousLinearEquiv.isOpen
  let U := fderiv ℝ f ⁻¹' I
  have hU : IsOpen U := hI.preimage (hf.continuous_fderiv (by simp))
  let M := N.restrOpen U hU
  have hM : (M : R → ActualRowGramKernel A × H) = f := rfl
  have hAM : A ∈ M.source := ⟨hAN,⟨L,hd.fderiv.symm⟩⟩
  have h0 : M A = 0 := actualRowAmbientCoordinates_center A hA
  have h0M : (0 : ActualRowGramKernel A × H) ∈ M.target := h0 ▸ M.map_source hAM
  have hInv0 : M.symm (0 : ActualRowGramKernel A × H) = A :=
    (congrArg (M.symm : (ActualRowGramKernel A × H) → R) h0.symm).trans (M.left_inv hAM)
  have hi : ContDiffOn ℝ ∞ (M.symm : (ActualRowGramKernel A × H) → R) M.target := by
    intro u hu
    have huU : M.symm u ∈ U := (M.map_target hu).2
    obtain ⟨e,he⟩ := huU
    have hC : ContDiffAt ℝ ∞ f (M.symm u) := hf.contDiffAt
    have hD : HasFDerivAt f e.toContinuousLinearMap (M.symm u) := by
      rw [he]
      exact (hC.differentiableAt (by simp)).hasFDerivAt
    have huN : u ∈ N.target := hu.1
    exact (N.contDiffAt_symm (f₀' := e) huN (by rwa [hN]) (by rwa [hN]) :
      ContDiffAt ℝ ∞ (M.symm : (ActualRowGramKernel A × H) → R) u).contDiffWithinAt
  have hdM : HasFDerivAt (M : R → ActualRowGramKernel A × H) L.toContinuousLinearMap (M.symm 0) := by
    rw [hInv0,hM]
    exact hd
  exact ⟨⟨M,hAM,hM,hi,M.hasFDerivAt_symm (f' := L) h0M hdM⟩⟩

#print axioms actualRowTangentProject_coe
#print axioms actualRowAmbientSplit_apply
#print axioms actualRowAmbientSplit_symm_apply
#print axioms actualRowAmbientCoordinates_smooth
#print axioms actualRowAmbientCoordinates_jet
#print axioms actualRowAmbientChart_nonempty
end CannasHarness.Smooth.HW20ActualRowLevel
