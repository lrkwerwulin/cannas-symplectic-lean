import CannasHarness.CodexAIGCChapter26MomentCorrection
import CannasHarness.CodexAIGCChapter26HaarAdjoint

/-! §26.3 PDF175:b005, Corollary 26.4: the genuine equivariant moment
map for an arbitrary compact group with perfect Lie algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open VectorField
namespace CannasHarness.Smooth.Ch26MomentExistence
open Ch26Comoment Ch25Curvature Ch26CEH1

section Group
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "br" => lieBracketAtUnit (D := D) (G := G)

private def inverseRightAction : SmoothAction D G D G where
  action := fun g p => p * g⁻¹
  one := by simp
  mul := by intros; simp [mul_assoc]
  smooth := contMDiff_snd.mul contMDiff_fst.inv

private def smoothLeft (X : D) : SmoothVectorField D G :=
  smoothFundamentalField inverseRightAction (-X)

private theorem smoothLeft_apply (X : D) (p : G) : (smoothLeft X).atPoint p =
    leftInvariantField (G := G) X p := by
  let L : G → G := fun g => p * g
  let i : G → G := fun g => g⁻¹
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have hi : ContMDiff ID ID ∞ i := contMDiff_id.inv
  have h := mfderiv_comp (x := (1 : G))
    (hL.mdifferentiableAt (x := i 1) (by simp)) (hi.mdifferentiableAt (by simp))
  rw [show i 1 = 1 from inv_one] at h
  let K : D →L[ℝ] D := mfderiv ID ID L (1 : G)
  have he : (smoothLeft X).atPoint p = K (mfderiv ID ID i 1 (-X)) :=
    DFunLike.congr_fun h (-X : D)
  rw [mfderiv_groupInv_atUnit,neg_neg] at he
  exact he

/-- The actual tangent adjoint of conjugation preserves the actual bracket. -/
theorem adjointCLM_preserves_tangentBracket (g : G) (X Y : D) :
    adjointCLM (D := D) g (br X Y) = br (adjointCLM (D := D) g X) (adjointCLM (D := D) g Y) := by
  let f : G → G := fun h => g * h * g⁻¹
  let F : D →L[ℝ] D := adjointCLM (D := D) g
  have hf : ContMDiff ID ID ∞ f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h1 : f 1 = 1 := by simp [f]
  have rel (p : G) (u : D) : mfderiv ID ID f p (leftInvariantField (G := G) u p) =
      leftInvariantField (G := G) (F u) (f p) := by
    let L : G → G := fun h => p * h
    let L' : G → G := fun h => f p * h
    have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
    have hL' : ContMDiff ID ID ∞ L' := contMDiff_const.mul contMDiff_id
    have he : f ∘ L = L' ∘ f := by funext h; simp [f,L,L',mul_assoc]
    have l := mfderiv_comp (x := (1 : G)) (hf.mdifferentiableAt (x := L 1) (by simp))
      (hL.mdifferentiableAt (by simp))
    have r := mfderiv_comp (x := (1 : G)) (hL'.mdifferentiableAt (x := f 1) (by simp))
      (hf.mdifferentiableAt (by simp))
    rw [he,r, h1, show L 1 = p from mul_one p] at l
    exact (DFunLike.congr_fun l u).symm
  have hr (u : D) (p : G) :
      mfderiv ID ID f p ((smoothLeft u).atPoint p) = (smoothLeft (F u)).atPoint (f p) := by
    rw [smoothLeft_apply,smoothLeft_apply]
    exact rel p u
  have h := mfderiv_mlieBracket_of_related hf (smoothLeft X) (smoothLeft Y)
    (smoothLeft (F X)) (smoothLeft (F Y)) 1 (hr X) (hr Y)
  have hl (u : D) : (smoothLeft u).atPoint = leftInvariantField (G := G) u :=
    funext (smoothLeft_apply u)
  rw [hl,hl,hl,hl] at h
  let b (p : G) : D := mlieBracket ID (leftInvariantField (G := G) (F X))
    (leftInvariantField (G := G) (F Y)) p
  change F (br X Y) = b (f 1) at h
  rw [h1] at h
  exact h

#print axioms adjointCLM_preserves_tangentBracket
end Group

section Action
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "br" => lieBracketAtUnit (D := D) (G := G)

/-- The smooth comoment lift is already equivariant on all components of
the group when H¹ vanishes. Pointwise, its adjoint-transport defect
annihilates the actual brackets by preservation of the symplectic form. -/
theorem comomentDual_isMomentMap_of_H1
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {L : D →ₗ[ℝ] (M → ℝ)}
    (hψ : ψ.IsSymplectic w) (h₁ : LieH1Vanishes (D := D) (G := G))
    (hL : IsComomentLift ψ w L) : IsMomentMap ψ w (comomentDual L) := by
  refine ⟨comomentDual_smooth L hL.1, fun X p v => comomentDual_hamiltonian (D := D) hL X p v, ?_⟩
  have he (g : G) (p : M) (X Y : D) :
      L (br (adjointCLM (D := D) g X) (adjointCLM (D := D) g Y)) (ψ.action g p) = L (br X Y) p := by
    have h := congrFun (hL.2.2 (adjointCLM (D := D) g X) (adjointCLM (D := D) g Y)) (ψ.action g p)
    have h' := congrFun (hL.2.2 X Y) p
    unfold poissonBracket at h h'
    rw [hL.2.1,hL.2.1] at h h'
    rw [h,h']
    let A : E →L[ℝ] E := mfderiv IE IE (ψ.action g) p
    have hx : A (ψ.fundamental X p) = ψ.fundamental (adjointCLM (D := D) g X) (ψ.action g p) :=
      action_derivative_fundamental ψ g p X
    have hy : A (ψ.fundamental Y p) = ψ.fundamental (adjointCLM (D := D) g Y) (ψ.action g p) :=
      action_derivative_fundamental ψ g p Y
    rw [← hx, ← hy]
    have hw := congrArg (fun F : Form E M 2 => F p ![ψ.fundamental X p,ψ.fundamental Y p]) (hψ g)
    change (w.form (ψ.action g p)) (fun i => A (![ψ.fundamental X p,ψ.fundamental Y p] i)) = _ at hw
    have ht : (fun i : Fin 2 => A (![ψ.fundamental X p,ψ.fundamental Y p] i)) =
        ![A (ψ.fundamental X p),A (ψ.fundamental Y p)] := by
      funext i
      fin_cases i <;> rfl
    rw [ht] at hw
    exact hw
  have htransport (g : G) (p : M) (X : D) :
      comomentDual L (ψ.action g p) (adjointCLM (D := D) g X) = comomentDual L p X := by
    let A := (comomentDual L (ψ.action g p)).comp (adjointCLM (D := D) g) - comomentDual L p
    have hz : A.toLinearMap = 0 := by
      apply h₁
      intro Y Z
      change L (adjointCLM (D := D) g (br Y Z)) (ψ.action g p) - L (br Y Z) p = 0
      rw [adjointCLM_preserves_tangentBracket, he, sub_self]
    exact sub_eq_zero.mp (DFunLike.congr_fun hz X)
  intro g p X
  have h := htransport g⁻¹ (ψ.action g p) X
  rw [← ψ.mul, inv_mul_cancel, ψ.one] at h
  exact h.symm

/-- Exact native proof of Corollary 26.4. In particular no connectedness of
the compact group or of the symplectic manifold is inferred or required. -/
theorem semisimpleMomentMapExistenceStatement_verified [CompactSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) :
    semisimpleMomentMapExistenceStatement ψ w := by
  intro hp hψ
  obtain ⟨h₁,h₂⟩ := (whiteheadStatement_verified (D := D) (G := G)).mp hp
  obtain ⟨τ,hτ⟩ := exists_smoothFundamentalLinearLift_of_H1 ψ w hψ h₁
  obtain ⟨L,hL⟩ := exists_corrected_comomentLift ψ w h₁ h₂ τ hτ
  exact ⟨hψ,comomentDual L,comomentDual_isMomentMap_of_H1 hψ h₁ hL⟩

#print axioms comomentDual_isMomentMap_of_H1
#print axioms semisimpleMomentMapExistenceStatement_verified
end Action
end CannasHarness.Smooth.Ch26MomentExistence
