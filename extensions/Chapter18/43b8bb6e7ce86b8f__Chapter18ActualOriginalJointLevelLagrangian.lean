import CannasHarness.Chapter18ActualJointRegularLevelAtlas
import CannasHarness.Chapter18ActualJointLagrangianTangent

/-! Cannas §18.4 p.110: the regular joint level of the original
half-dimensional involutive family is an actual Lagrangian submanifold.
This is the opening regular-level assertion of Theorem 18.12.
It neither assumes nor proves any flow completeness, homogeneous
coordinate, or action-angle assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual joint regular level has the inherited Hausdorff
subtype topology when the ambient Hamiltonian manifold is Hausdorff.
Here its genuine smooth structure and literal closed inclusion are
constructed, with exactly the kernel of the named joint derivative
as tangent image and vanishing pullback of the named symplectic form.
Only commuting values on the level itself are needed. -/
theorem actual_original_joint_regular_level_lagrangian (w : SymplecticForm E M)
    (f : Fin n → M → ℝ) (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (c : Y)
    (hdim : Module.finrank ℝ E = 2 * n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap f) p.val))
    (hinv : ∀ (p : JointLevel (actualJointIntegralMap f) c) i j,
      actualJointPoissonValue w (f i) (f j) p.val = 0) :
    let Z := JointLevel (actualJointIntegralMap f) c
    ∃ C : ChartedSpace Y Z,
      letI := C
      ∃ (_ : IsManifold IY ∞ Z) (S : ClosedSubmanifold Y Z E M),
        S.inclusion = Subtype.val ∧ IsLagrangianSubmanifold w S ∧
        ∀ p : Z,
          let A : Y →L[ℝ] E := mfderiv IY IM S.inclusion p
          let D : E →L[ℝ] Y := mfderiv IM IY (actualJointIntegralMap f) p.val
          A.range = D.ker ∧
          A.range = Submodule.span ℝ (range (fun i => actualJointHamiltonianVector w (f i) p.val)) := by
  let F : M → Y := actualJointIntegralMap f
  let Z := JointLevel F c
  have hF := actualJointIntegralMap_smooth f hf
  have hY : Module.finrank ℝ Y = n := by simp
  have hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hY,two_mul]
  let G := actualJointRegularAtlas (Q := Y) F c hF hreg hd
  letI := G.chartedSpace
  letI := G.isManifold
  let S := G.closedSubmanifold hF
  have hk (p : Z) : (mfderiv IY IM (Subtype.val : Z → M) p).range =
      (mfderiv IM IY F p.val).ker := G.inclusion_range_eq_joint_kernel hF hreg hd p
  have hi (p : Z) := actualJointIntegral_kernel_span_isotropic w f hf p.val hdim (hreg p) (hinv p)
  refine ⟨G.chartedSpace,G.isManifold,S,rfl,⟨?_,?_⟩,?_⟩
  · change (Form.pullback (Subtype.val : Z → M) w.form : Form Y Z 2) = 0
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let d : Y →L[ℝ] E := mfderiv IY IM (Subtype.val : Z → M) p
    let B : E →L[ℝ] Y := mfderiv IM IY F p.val
    change (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p.val) (fun j => d (v j)) = 0
    have he : (fun j : Fin 2 => d (v j)) = ![d (v 0),d (v 1)] := by
      funext j
      fin_cases j <;> rfl
    rw [he]
    have hmem (j : Fin 2) : B (d (v j)) = 0 := by
      show d (v j) ∈ B.ker
      exact hk p ▸ (show d (v j) ∈ d.range from ⟨v j,rfl⟩)
    exact (hi p).2 (d (v 0)) (d (v 1)) (hmem 0) (hmem 1)
  · rw [hY,hdim]
  · intro p
    exact ⟨hk p,(hk p).trans (hi p).1.symm⟩

#print axioms actual_original_joint_regular_level_lagrangian
end CannasHarness.Smooth.Ch18JointRegular
