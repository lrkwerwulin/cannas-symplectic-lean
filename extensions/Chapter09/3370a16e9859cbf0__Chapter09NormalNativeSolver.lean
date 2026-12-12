import CannasHarness.Chapter09NormalCoordinateSolver
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalNativeSolver
open CannasHarness.Linear Ch13RawTwoFormPairing Ch09NormalCoordinateSolver
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem lift_unique (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V)
    (hg : ∀ v : V, v≠0 → 0<G v v)
    (hLag : CannasHarness.Linear.IsLagrangian (asBilinear w) A.toLinearMap.range)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W)
    (ξ : StrongDual ℝ W) (v : V)
    (h1 : ∀ u : W, G v (A u)=0) (h2 : ∀ u : W, w ![v,A u]=ξ u) :
    v=lift G w A ξ := by
  have hB : block G w A v=(0,ξ) := by
    apply Prod.ext
    · ext u
      exact h1 u
    · ext u
      change twoFormFlat w v (A u)=ξ u
      rw [twoFormFlat_apply]
      exact h2 u
  apply (block_isInvertible G w A hg hLag hdim).injective
  change block G w A v=block G w A ((block G w A).inverse (0,ξ))
  rw [(block_isInvertible G w A hg hLag hdim).self_apply_inverse]
  exact hB

theorem block_contDiff :
    ContDiff ℝ ∞ (fun t : (V →L[ℝ] StrongDual ℝ V) × (TwoForm V × (W →L[ℝ] V)) =>
      block t.1 t.2.1 t.2.2) := by
  rw [← contDiffOn_univ]
  exact block_contDiffOn contDiffOn_fst contDiffOn_snd.fst contDiffOn_snd.snd

variable {D H P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H}
  [TopologicalSpace P] [ChartedSpace H P]

/-- Actual C∞ normal inverse over a manifold parameter. Its
invertibility follows from the true fiber equations at the point. -/
theorem lift_contMDiffAt {G : P → V →L[ℝ] StrongDual ℝ V}
    {w : P → TwoForm V} {A : P → W →L[ℝ] V} {p : P}
    (hG : ContMDiffAt I 𝓘(ℝ,V →L[ℝ] StrongDual ℝ V) ∞ G p)
    (hw : ContMDiffAt I 𝓘(ℝ,TwoForm V) ∞ w p)
    (hA : ContMDiffAt I 𝓘(ℝ,W →L[ℝ] V) ∞ A p)
    (hg : ∀ v : V, v≠0 → 0<G p v v)
    (hLag : CannasHarness.Linear.IsLagrangian (asBilinear (w p)) (A p).toLinearMap.range)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) :
    ContMDiffAt I 𝓘(ℝ,StrongDual ℝ W →L[ℝ] V) ∞
      (fun x => lift (G x) (w x) (A x)) p := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hB : ContMDiffAt I 𝓘(ℝ,V →L[ℝ] (StrongDual ℝ W × StrongDual ℝ W)) ∞
      (fun x => block (G x) (w x) (A x)) p :=
    (block_contDiff (V := V) (W := W)).contMDiff.contMDiffAt.comp p
      (hG.prodMk_space (hw.prodMk_space hA))
  have hInv := ((block_isInvertible (G p) (w p) (A p) hg hLag hdim).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp p hB
  exact hInv.clm_comp contMDiffAt_const

def frameA (e : V ≃L[ℝ] V) (d : W ≃L[ℝ] W) (A : W →L[ℝ] V) : W →L[ℝ] V :=
  e.symm.toContinuousLinearMap.comp (A.comp d.toContinuousLinearMap)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem frameA_range (e : V ≃L[ℝ] V) (d : W ≃L[ℝ] W) (A : W →L[ℝ] V) (x : V) :
    x∈(frameA e d A).toLinearMap.range ↔ e x∈A.toLinearMap.range := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨d u,?_⟩
    exact (e.apply_symm_apply (A (d u))).symm
  · rintro ⟨u,hu⟩
    change A u=e x at hu
    refine ⟨d.symm u,?_⟩
    change e.symm (A (d (d.symm u)))=x
    rw [d.apply_symm_apply,hu,e.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
theorem frame_twoForm (w : TwoForm V) (e : V ≃L[ℝ] V) (x y : V) :
    asBilinear (w.compContinuousLinearMap e.toContinuousLinearMap) x y=
      asBilinear w (e x) (e y) := by
  rw [asBilinear_apply,asBilinear_apply]
  apply congrArg w
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem frame_lagrangian (w : TwoForm V) (e : V ≃L[ℝ] V) (d : W ≃L[ℝ] W)
    (A : W →L[ℝ] V) (hLag : CannasHarness.Linear.IsLagrangian (asBilinear w) A.toLinearMap.range) :
    CannasHarness.Linear.IsLagrangian
      (asBilinear (w.compContinuousLinearMap e.toContinuousLinearMap)) (frameA e d A).toLinearMap.range := by
  ext x
  constructor
  · intro hx y hy
    change asBilinear (w.compContinuousLinearMap e.toContinuousLinearMap) x y=0
    rw [frame_twoForm]
    exact hLag.isIsotropic ((frameA_range e d A x).mp hx) _ ((frameA_range e d A y).mp hy)
  · intro hx
    apply (frameA_range e d A x).mpr
    have ho : e x∈orthogonal (asBilinear w) A.toLinearMap.range := by
      intro y hy
      have hys : e.symm y∈(frameA e d A).toLinearMap.range :=
        (frameA_range e d A (e.symm y)).mpr ((e.apply_symm_apply y).symm ▸ hy)
      have h := hx (e.symm y) hys
      change asBilinear (w.compContinuousLinearMap e.toContinuousLinearMap) x (e.symm y)=0 at h
      rw [frame_twoForm,e.apply_symm_apply] at h
      exact h
    exact hLag.symm ▸ ho

#print axioms lift_unique
#print axioms lift_contMDiffAt
#print axioms frameA_range
#print axioms frame_lagrangian
end CannasHarness.Smooth.Ch09NormalNativeSolver
