import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29NativeProductVerticalLemma

variable {E F S T HM HN HG HB M N G B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace HM] [TopologicalSpace HN] [TopologicalSpace HG] [TopologicalSpace HB]
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace G] [ChartedSpace HG G] [TopologicalSpace B] [ChartedSpace HB B]
  {Im : ModelWithCorners ℝ E HM} {In : ModelWithCorners ℝ F HN}
  {Ig : ModelWithCorners ℝ S HG} {Ib : ModelWithCorners ℝ T HB}

/-- The differential of the second component in a native product. -/
theorem nativeProductProjection_jet
    (e : Diffeomorph Im (Ig.prod Ib) M (G × B) ∞) (b : Diffeomorph In Ib N B ∞)
    (p : M → N) (hp : ContMDiff Im In ∞ p)
    (he : (b : N → B) ∘ p = (Prod.snd : G × B → B) ∘ e) (x : M) (u : E) :
    mfderiv In Ib b (p x) (mfderiv Im In p x u) = (mfderiv Im (Ig.prod Ib) e x u).2 := by
  have he' := (e.contMDiff x).mdifferentiableAt (by simp)
  have p' := (hp x).mdifferentiableAt (by simp)
  have b' := (b.contMDiff (p x)).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp_apply x b' p' u
  rw [he] at hleft
  have hright : mfderiv Im Ib ((Prod.snd : G × B → B) ∘ e) x u =
      (mfderiv Im (Ig.prod Ib) e x u).2 := by
    rw [mfderiv_comp_apply x mdifferentiableAt_snd he' u, mfderiv_snd] ; rfl
  exact hleft.symm.trans hright

/-- After a native product chart, a smooth map with constant second
component has exactly zero second derivative and the stated first one. -/
theorem nativeProductFirstFactor_jet
    (e : Diffeomorph Im (Ig.prod Ib) M (G × B) ∞) (r : Diffeomorph Ig Ig G G ∞)
    (o : G → M) (ho : ContMDiff Ig Im ∞ o)
    (x : M) (g : G) (hx : o g = x) (u₀ : B)
    (he : (e : M → G × B) ∘ o = fun a ↦ (r a,u₀)) (v : S) :
    mfderiv Im (Ig.prod Ib) e x (mfderiv Ig Im o g v) = (mfderiv Ig Ig r g v,0) := by
  have he' := (e.contMDiff x).mdifferentiableAt (by simp)
  have o' := (ho g).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp_apply_of_eq g he' o' hx v
  rw [he] at hleft
  have hr : MDifferentiableAt Ig Ig r g := (r.contMDiff g).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt Ig Ib (fun _ : G ↦ u₀) g := mdifferentiableAt_const
  have hright : mfderiv Ig (Ig.prod Ib) (fun a : G ↦ (r a,u₀)) g v = (mfderiv Ig Ig r g v,0) := by
    rw [mfderiv_prodMk hr hc,mfderiv_const] ; rfl
  exact hleft.symm.trans hright

#print axioms nativeProductProjection_jet
#print axioms nativeProductFirstFactor_jet
end CannasHarness.Chapter29NativeProductVerticalLemma
