import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Native Lie brackets of actual commutative real Lie groups vanish.
The proof differentiates the genuine inversion map and compares its
pullback on actual left invariant vector fields. No additive or
abstract replacement Lie algebra is introduced. -/

namespace CannasHarness.Smooth.Ch26Commutative

open Function IsManifold VectorField
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
  (I : ModelWithCorners ℝ E H) [LieGroup I (minSmoothness ℝ 3) G]

local notation "𝔤" => GroupLieAlgebra I G

private theorem nativeInv_mdifferentiableAt (g : G) :
    MDifferentiableAt I I (fun q : G => q⁻¹) g :=
  (contMDiff_inv I (minSmoothness ℝ 3)).contMDiffAt.mdifferentiableAt (by
    simp [minSmoothness_of_isRCLikeNormedField])

private theorem nativeMul_mfderiv_at_one_pair (u v : E) :
    (show E from mfderiv (I.prod I) I (fun p : G × G => p.1*p.2) (1:G × G) (u,v)) = u+v := by
  have hM : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1*p.2) (1:G × G) :=
    (contMDiff_mul I (minSmoothness ℝ 3)).contMDiffAt.mdifferentiableAt (by
      simp [minSmoothness_of_isRCLikeNormedField])
  rw [mfderiv_prod_eq_add_apply hM]
  change (show E from mfderiv I I (fun z : G => z*1) (1:G) u) +
    (show E from mfderiv I I (fun z : G => 1*z) (1:G) v) = u+v
  rw [show (fun z : G => z*1) = id from funext mul_one,
    show (fun z : G => 1*z) = id from funext one_mul,mfderiv_id]
  rfl

/-- Real differential of the actual group inversion at its identity. -/
theorem nativeInv_mfderiv_one_apply (v : 𝔤) :
    (show E from mfderiv I I (fun q : G => q⁻¹) (1:G) v) = -(show E from v) := by
  let F : G → G × G := fun q => (q,q⁻¹)
  let M : G × G → G := fun p => p.1*p.2
  let w : E := mfderiv I I (fun q : G => q⁻¹) (1:G) v
  have hfi : MDifferentiableAt I I (fun q : G => q⁻¹) (1:G) := nativeInv_mdifferentiableAt I 1
  have hF : MDifferentiableAt I (I.prod I) F (1:G) := mdifferentiableAt_id.prodMk hfi
  have hM : MDifferentiableAt (I.prod I) I M (1:G × G) :=
    (contMDiff_mul I (minSmoothness ℝ 3)).contMDiffAt.mdifferentiableAt (by
      simp [minSmoothness_of_isRCLikeNormedField])
  have hF1 : F (1:G) = (1:G × G) := by simp [F]
  have hc : M ∘ F = (fun _ : G => (1:G)) := by
    funext q
    exact mul_inv_cancel q
  have hsum : (0:E) = (show E from v)+w := by
    calc
      _ = (show E from mfderiv I I (M ∘ F) (1:G) v) := by
        rw [hc,mfderiv_const]
        rfl
      _ = (show E from mfderiv (I.prod I) I M (1:G × G)
          (mfderiv I (I.prod I) F (1:G) v)) :=
        mfderiv_comp_apply_of_eq (1:G) hM hF hF1 v
      _ = (show E from mfderiv (I.prod I) I M (1:G × G) ((show E from v),w)) := by
        change (show E from mfderiv (I.prod I) I M (1:G × G)
          (mfderiv I (I.prod I) (fun q : G => (id q,q⁻¹)) (1:G) v)) = _
        rw [mfderiv_prodMk mdifferentiableAt_id hfi,mfderiv_id]
        rfl
      _ = (show E from v)+w := nativeMul_mfderiv_at_one_pair I _ _
  change w = -(show E from v)
  apply eq_neg_iff_add_eq_zero.mpr
  exact (add_comm w (show E from v)).trans hsum.symm

private def nativeInvCLM (g : G) : E →L[ℝ] E :=
  mfderiv I I (fun q : G => q⁻¹) g

private theorem nativeInv_involutive_mfderiv (g : G) :
    (nativeInvCLM I g⁻¹).comp (nativeInvCLM I g) = ContinuousLinearMap.id ℝ E := by
  unfold nativeInvCLM
  rw [← mfderiv_comp g (nativeInv_mdifferentiableAt I g⁻¹) (nativeInv_mdifferentiableAt I g),
    show (fun q : G => q⁻¹) ∘ (fun q : G => q⁻¹) = id from funext inv_inv,
    mfderiv_id]
  rfl

theorem nativeInv_mfderiv_inverse (g : G) :
    (mfderiv I I (fun q : G => q⁻¹) g).inverse =
      mfderiv I I (fun q : G => q⁻¹) g⁻¹ := by
  change (nativeInvCLM I g).inverse = nativeInvCLM I g⁻¹
  apply ContinuousLinearMap.inverse_eq
  · have h := nativeInv_involutive_mfderiv I g⁻¹
    rw [inv_inv] at h
    exact h
  · exact nativeInv_involutive_mfderiv I g

/-- In a commutative group the actual inversion is a homomorphism.
Its derivative therefore sends the original left-invariant field
to the field of the negative tangent at the inverse point. -/
theorem nativeCommInv_pushes_leftInvariant
    (hcomm : ∀ g h : G, g*h = h*g) (v : 𝔤) (g : G) :
    (show E from mfderiv I I (fun q : G => q⁻¹) g (mulInvariantVectorField v g)) =
      (show E from mulInvariantVectorField (-v) g⁻¹) := by
  let F : G → G := fun q => q⁻¹
  let L : G → G := fun q => g*q
  let J : G → G := fun q => g⁻¹*q
  have he : F ∘ L = J ∘ F := by
    funext q
    change (g*q)⁻¹ = g⁻¹*q⁻¹
    rw [mul_inv_rev,hcomm q⁻¹ g⁻¹]
  have hL : MDifferentiableAt I I L (1:G) :=
    (contMDiff_mul_left (I := I) (n := minSmoothness ℝ 3) (a := g)).contMDiffAt.mdifferentiableAt (by
      simp [minSmoothness_of_isRCLikeNormedField])
  have hJ : MDifferentiableAt I I J (F (1:G)) :=
    (contMDiff_mul_left (I := I) (n := minSmoothness ℝ 3) (a := g⁻¹)).contMDiffAt.mdifferentiableAt (by
      simp [minSmoothness_of_isRCLikeNormedField])
  have hL1 : L (1:G) = g := mul_one g
  calc
    _ = (show E from mfderiv I I (F ∘ L) (1:G) v) :=
      (mfderiv_comp_apply_of_eq (1:G) (nativeInv_mdifferentiableAt I g) hL hL1 v).symm
    _ = (show E from mfderiv I I (J ∘ F) (1:G) v) := by rw [he]
    _ = (show E from mfderiv I I J (F (1:G)) (mfderiv I I F (1:G) v)) :=
      mfderiv_comp_apply _ hJ (nativeInv_mdifferentiableAt I (1:G)) v
    _ = _ := by
      let D (q : G) : E →L[ℝ] E := mfderiv I I J q
      have hF1 : F (1:G) = 1 := inv_one
      have hsign : nativeInvCLM I (1:G) (show E from v) = -(show E from v) :=
        nativeInv_mfderiv_one_apply I v
      change D (F (1:G)) (nativeInvCLM I (1:G) (show E from v)) = _
      calc
        _ = D (1:G) (nativeInvCLM I (1:G) (show E from v)) :=
          congrArg (fun q : G => D q (nativeInvCLM I (1:G) (show E from v))) hF1
        _ = D (1:G) (-(show E from v)) := congrArg (fun z : E => D (1:G) z) hsign
        _ = _ := rfl

theorem nativeCommInv_pulls_leftInvariant
    (hcomm : ∀ g h : G, g*h = h*g) (v : 𝔤) :
    mpullback I I (fun q : G => q⁻¹) (mulInvariantVectorField v) = mulInvariantVectorField (-v) := by
  funext g
  rw [mpullback_apply,nativeInv_mfderiv_inverse]
  let V (q : G) : E := mulInvariantVectorField (-v) q
  change (show E from mfderiv I I (fun q : G => q⁻¹) g⁻¹
    (mulInvariantVectorField v g⁻¹)) = V g
  exact (nativeCommInv_pushes_leftInvariant I hcomm v g⁻¹).trans (congrArg V (inv_inv g))

variable [CompleteSpace E]

/-- The intrinsic bracket of a real Lie group with its actual
commutative multiplication is identically zero. -/
theorem nativeCommGroupLieBracket_zero
    (hcomm : ∀ g h : G, g*h = h*g) (v w : 𝔤) : (⁅v,w⁆ : 𝔤) = 0 := by
  have hV := mdifferentiableAt_mulInvariantVectorField (I:=I) (g:=(1:G)⁻¹) v
  have hW := mdifferentiableAt_mulInvariantVectorField (I:=I) (g:=(1:G)⁻¹) w
  have h := mpullback_mlieBracket (I:=I) (I':=I)
    (n:=minSmoothness ℝ 3) (f:=fun q : G => q⁻¹) (x₀:=(1:G))
    hV hW (contMDiff_inv I (minSmoothness ℝ 3)).contMDiffAt
    (minSmoothness_monotone (by norm_cast))
  rw [nativeCommInv_pulls_leftInvariant I hcomm v,nativeCommInv_pulls_leftInvariant I hcomm w,
    mpullback_apply,nativeInv_mfderiv_inverse,inv_one] at h
  have hh : (-(⁅v,w⁆ : 𝔤)) = ⁅-v,-w⁆ :=
    (nativeInv_mfderiv_one_apply I (⁅v,w⁆ : 𝔤)).symm.trans h
  simp only [neg_lie,lie_neg,neg_neg] at hh
  have hz : (2:ℝ) • (⁅v,w⁆ : 𝔤) = 0 := by
    calc
      _ = (⁅v,w⁆ : 𝔤) + ⁅v,w⁆ := two_smul _ _
      _ = (-(⁅v,w⁆ : 𝔤)) + ⁅v,w⁆ := congrArg (fun x : 𝔤 => x + ⁅v,w⁆) hh.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)).mp hz

#print axioms nativeInv_mfderiv_one_apply
#print axioms nativeInv_mfderiv_inverse
#print axioms nativeCommInv_pulls_leftInvariant
#print axioms nativeCommGroupLieBracket_zero

end
end CannasHarness.Smooth.Ch26Commutative
