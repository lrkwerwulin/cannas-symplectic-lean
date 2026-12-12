import CannasHarness.Chapter06EuclideanNormalGeometry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06NormalProjectionSubmersion
open Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The ACTUAL normal bundle projection is a submersion everywhere,
not only on its zero section. The local right inverse is constructed
using the original native normal trivialization at the given vector. -/
theorem native_projection_surjective (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (n : OrthogonalNormalBundle S g) :
    letI := Ch09GeneralNormalAtlas.nativeAtlas S g
    Function.Surjective (mfderiv IE IF (fun z : OrthogonalNormalBundle S g => z.1.1) n) := by
  letI := Ch09GeneralNormalAtlas.nativeAtlas S g
  letI := Ch09GeneralNormalAtlas.native_manifold S g
  let p := n.1.1
  let d := data S g p
  let C := fixedNormal S g p
  let w : C := (forward S g p n).2
  let R : N → OrthogonalNormalBundle S g := fun q => inverse S g p d (q,w)
  let P : OrthogonalNormalBundle S g → N := fun z => z.1.1
  have hR : ContMDiffAt IF IE ∞ R p :=
    (inverse_native_smoothAt S g p (p,w) d.center).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hRn : R p = n := by
    exact inverse_forward S g p d n d.center
  have hPR : P ∘ R = id := by
    funext q
    exact inverse_projection S g p d (q,w)
  have hP := (native_projection_smooth S g).contMDiffAt (x := n) |>.mdifferentiableAt (by simp)
  have hP' : MDifferentiableAt IE IF P (R p) := hRn.symm ▸ hP
  have hd : (show F →L[ℝ] F from mfderiv IF IF (P ∘ R) p) =
      (show E →L[ℝ] F from mfderiv IE IF P (R p)).comp
        (show F →L[ℝ] E from mfderiv IF IE R p) :=
    mfderiv_comp p hP' (hR.mdifferentiableAt (by simp))
  rw [hPR,mfderiv_id] at hd
  intro u
  refine ⟨mfderiv IF IE R p u,?_⟩
  have h := congrArg (fun T : F →L[ℝ] F => T u) hd
  change u = (show E →L[ℝ] F from mfderiv IE IF P (R p))
    ((show F →L[ℝ] E from mfderiv IF IE R p) u) at h
  change (show E →L[ℝ] F from mfderiv IE IF P n)
    ((show F →L[ℝ] E from mfderiv IF IE R p) u) = u
  rw [hRn] at h
  exact h.symm

/-- Transporting the genuine normal projection through a TRUE native
inverse yields a true smooth local submersion. No surjective derivative
or inverse-smoothness witness is left as a premise. -/
theorem inverse_projection_submersion (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := Ch09GeneralNormalAtlas.nativeAtlas S g
    ∀ (e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞) (p : M),
      p ∈ e.target →
      ContMDiffAt IE IF ∞ (fun y => (e.symm y).1.1) p ∧
      Function.Surjective (mfderiv IE IF (fun y => (e.symm y).1.1) p) := by
  letI := Ch09GeneralNormalAtlas.nativeAtlas S g
  letI := Ch09GeneralNormalAtlas.native_manifold S g
  intro e p hp
  have he : ContMDiffAt IE IE ∞ e.symm p :=
    e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hp)
  have hP := (native_projection_smooth S g).contMDiffAt (x := e.symm p)
  refine ⟨hP.comp p he,?_⟩
  have hd : (show E →L[ℝ] F from mfderiv IE IF (fun y => (e.symm y).1.1) p) =
      (show E →L[ℝ] F from mfderiv IE IF (fun z : OrthogonalNormalBundle S g => z.1.1) (e.symm p)).comp
        (show E →L[ℝ] E from mfderiv IE IE e.symm p) :=
    mfderiv_comp p (hP.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have hSurj : Function.Surjective
      ((show E →L[ℝ] F from mfderiv IE IF (fun z : OrthogonalNormalBundle S g => z.1.1) (e.symm p)).comp
        (show E →L[ℝ] E from mfderiv IE IE e.symm p)) :=
    (native_projection_surjective S g (e.symm p)).comp
      ((PartialDiffeomorph.isLocalDiffeomorphAt IE IE ∞ e.symm hp).mfderivToContinuousLinearEquiv
        (by simp)).surjective
  change Function.Surjective (show E →L[ℝ] F from mfderiv IE IF (fun y => (e.symm y).1.1) p)
  intro u
  obtain ⟨v,hv⟩ := hSurj u
  refine ⟨v,?_⟩
  have hh := congrArg (fun T : E →L[ℝ] F => T v) hd
  exact hh.trans hv

#print axioms native_projection_surjective
#print axioms inverse_projection_submersion
end CannasHarness.Smooth.Ch06NormalProjectionSubmersion
