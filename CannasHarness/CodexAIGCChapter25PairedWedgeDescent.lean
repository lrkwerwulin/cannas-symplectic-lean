import CannasHarness.CodexAIGCChapter25BaseBumpExtension
import CannasHarness.CodexAIGCUnnumbered25BasicSmoothDescent

/-! Cannas §25.3, PDF166:b008–009, printed p.158.
The actual smooth paired wedge descends uniquely to the native base. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25IntegratedWedge
open Ch25InvariantWedge Ch25ConnectionAffine Ch25BasicDescent

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pairedWedge_inChart_eq (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (a b : LieValuedOneForm E M D) (p : M) (y : E) :
    (pairedWedge κ a b).inChart p y =
      pairedWedge κ (a.inChart p) (b.inChart p) y := by
  let c := chartAt E p
  let q := c.symm y
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have hLv : (fun i => L (v i)) = ![L (v 0),L (v 1)] := by funext i; fin_cases i <;> rfl
  change pairedWedge κ a b q (fun i => L (v i)) = pairedWedge κ (a.inChart p) (b.inChart p) y v
  rw [hLv]
  conv_rhs => rw [hv]
  change Form.eval₂ (pairedWedge κ a b) q (L (v 0)) (L (v 1)) =
    Form.eval₂ (pairedWedge κ (a.inChart p) (b.inChart p)) y (v 0) (v 1)
  rw [pairedWedge_eval, pairedWedge_eval]
  rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pairedWedge_isSmooth (ψ : SmoothAction D G E M)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (a b : differenceForms ψ) :
    (pairedWedge κ a.val b.val).IsSmooth := by
  intro p
  let La := a.val.inChart p
  let Lb := b.val.inChart p
  let basis := Module.finBasis ℝ E
  let J := Fin 2 → Fin (Module.finrank ℝ E)
  let V := E [⋀^Fin 2]→L[ℝ] ℝ
  let ev : V →ₗ[ℝ] (J → ℝ) :=
    {toFun := fun A u => A (fun i => basis (u i))
     map_add' := by intro A B; ext u; rfl
     map_smul' := by intro t A; ext u; rfl}
  have hi : Injective ev := by
    intro A B he
    have hh := Module.Basis.ext_multilinear (f := A.toAlternatingMap.toMultilinearMap)
      (g := B.toAlternatingMap.toMultilinearMap) (fun _ => basis) (fun u => congrFun he u)
    ext u
    exact DFunLike.congr_fun hh u
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.mpr hi)
  let Lc := L.toContinuousLinearMap
  let C : E → V := (pairedWedge κ a.val b.val).inChart p
  have hev : ContDiffOn ℝ ∞ (fun y => ev (C y)) (chartAt E p).target := by
    apply contDiffOn_pi.2
    intro u
    let v := basis (u 0)
    let w := basis (u 1)
    have hA (z : E) : ContDiffOn ℝ ∞ (fun y => La y z) (chartAt E p).target :=
      (a.property.smooth p).clm_apply contDiffOn_const
    have hB (z : E) : ContDiffOn ℝ ∞ (fun y => Lb y z) (chartAt E p).target :=
      (b.property.smooth p).clm_apply contDiffOn_const
    have hκ (v w : E) : ContDiffOn ℝ ∞ (fun y => κ (La y v) (Lb y w)) (chartAt E p).target :=
      (κ.contDiff.comp_contDiffOn (hA v)).clm_apply (hB w)
    apply ((hκ v w).sub (hκ w v)).congr
    intro y _
    change C y (fun i => basis (u i)) = _
    rw [show (fun i => basis (u i)) = ![v,w] by funext i; fin_cases i <;> rfl]
    have hchart : C y = pairedWedge κ La Lb y := pairedWedge_inChart_eq κ a.val b.val p y
    rw [hchart]
    exact pairedWedge_eval κ La Lb y v w
  have hs := Lc.contDiff.comp_contDiffOn hev
  apply hs.congr
  intro y _
  exact (LinearMap.congr_fun hL (C y)).symm

theorem hasPairedWedgeDescent_native
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :
    HasPairedWedgeDescent ψ π κ := by
  intro a b
  exact basicTwoForm_exists_smoothDescended hπ
    ⟨pairedWedge_isSmooth ψ κ a b, pairedWedge_horizontal ψ π hπ κ a b,
      pairedWedge_invariant ψ κ hκ a b⟩

open Ch25Curvature

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B] in
theorem descendedWedge_principalTest_slice_eval
    (ψ : SmoothAction D G E M) (π : M → B)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ)
    (e : OpenPartialHomeomorph M (B × G))
    (c : B → SurfaceModel →L[ℝ] D)
    (hb : b.val = principalTestOneForm π e c)
    (p : M) (hp : p ∈ e.source) (hgroup : (e p).2 = 1)
    (L : SurfaceModel →L[ℝ] E)
    (hL : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,SurfaceModel) π p : E →L[ℝ] SurfaceModel).comp L =
      ContinuousLinearMap.id ℝ SurfaceModel)
    (v w : SurfaceModel) :
    Form.eval₂ (descendedWedge h a b).val (π p) v w =
      κ (a.val p (L v)) (c (π p) w) - κ (a.val p (L w)) (c (π p) v) := by
  let Dπ : E →L[ℝ] SurfaceModel := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,SurfaceModel) π p
  have hL' (z : SurfaceModel) : Dπ (L z) = z := DFunLike.congr_fun hL z
  have hβ := congrArg (fun A : Form E M 2 => Form.eval₂ A p (L v) (L w))
    (descendedWedge_pullback h a b)
  have hpull : Form.eval₂ (descendedWedge h a b).val (π p) (Dπ (L v)) (Dπ (L w)) =
      Form.eval₂ (pairedWedge κ a.val b.val) p (L v) (L w) := by
    have hvec : (fun i : Fin 2 => Dπ (![L v,L w] i)) = ![Dπ (L v),Dπ (L w)] := by
      funext i
      fin_cases i <;> rfl
    change (descendedWedge h a b).val (π p) ![Dπ (L v),Dπ (L w)] = _
    rw [← hvec]
    exact hβ
  rw [hL',hL',pairedWedge_eval] at hpull
  have htest (z : SurfaceModel) : b.val p (L z) = c (π p) z :=
    (congrArg (fun A : LieValuedOneForm E M D => A p (L z)) hb).trans
      ((DFunLike.congr_fun (principalTestOneForm_identity_slice π e c p hp hgroup) (L z)).trans
        (congrArg (c (π p)) (hL' z)))
  rw [htest,htest] at hpull
  exact hpull

#print axioms descendedWedge_principalTest_slice_eval
#print axioms pairedWedge_inChart_eq
#print axioms pairedWedge_isSmooth
#print axioms hasPairedWedgeDescent_native
end CannasHarness.Smooth.Ch25IntegratedWedge
