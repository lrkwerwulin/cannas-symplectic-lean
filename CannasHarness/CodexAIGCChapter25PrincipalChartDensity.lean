import CannasHarness.CodexAIGCChapter25PairedWedgeDescent

/-! Cannas §25.3, PDF166:b008–010, printed p.158.
Actual chart density of the descended paired wedge through a smooth identity slice. -/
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

open Ch25Curvature

local notation "X" => SurfaceModel

def principalIdentitySection (e : OpenPartialHomeomorph M (B × G)) (x : B) : M :=
  e.symm (x,1)

def principalIdentityCoefficient (e : OpenPartialHomeomorph M (B × G))
    (a : LieValuedOneForm E M D) (q : B) : LieValuedOneForm X X D :=
  fun y => (a ((principalIdentitySection e) ((chartAt X q).symm y))).comp
    ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) (principalIdentitySection e) ((chartAt X q).symm y) : X →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (chartAt X q).symm y : X →L[ℝ] X))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem descendedWedge_principalTest_chart_eval
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hU : IsOpen U) (ht : e.target = U ×ˢ (Set.univ : Set G))
    (he : ContMDiffOn (𝓘(ℝ,X).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hbase : ∀ p ∈ e.source, (e p).1 = π p)
    (q : B) (k : X → X →L[ℝ] D)
    (hb : b.val = principalTestOneForm π e (baseChartTestOneForm q k))
    (y : X) (hy : y ∈ (chartAt X q).target) (hUy : (chartAt X q).symm y ∈ U)
    (v w : X) :
    (descendedWedge h a b).val.inChart q y ![v,w] =
      Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y v w := by
  let c := chartAt X q
  let x := c.symm y
  let s := principalIdentitySection e
  let p := s x
  have his (z : B) (hz : z ∈ U) : (z, (1 : G)) ∈ e.target := by
    rw [ht]
    exact ⟨hz,mem_univ _⟩
  have hp : p ∈ e.source := e.map_target (his x hUy)
  have hgroup : (e p).2 = 1 := congrArg Prod.snd (e.right_inv (his x hUy))
  have hpx (z : B) (hz : z ∈ U) : π (s z) = z := by
    have hs := e.right_inv (his z hz)
    exact (hbase (s z) (e.map_target (his z hz))).symm.trans (congrArg Prod.fst hs)
  have hxs := hpx x hUy
  have hpair : ContMDiff (𝓘(ℝ,X)) (𝓘(ℝ,X).prod 𝓘(ℝ,D)) ∞
    (fun z : B => (z,(1 : G))) := contMDiff_id.prodMk contMDiff_const
  have hS : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ s x :=
    ((he _ (his x hUy)).contMDiffAt (e.open_target.mem_nhds (his x hUy))).comp x hpair.contMDiffAt
  let L : X →L[ℝ] E := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) s x
  let J : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm y
  have hloc : π ∘ s =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hUy) hpx
  have hD : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,X) π p : E →L[ℝ] X).comp L = ContinuousLinearMap.id ℝ X := by
    have hcomp := mfderiv_comp x (hπ.projection_smooth.mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp))
    exact hcomp.symm.trans ((hloc.mfderiv_eq (I := 𝓘(ℝ,X)) (I' := 𝓘(ℝ,X))).trans mfderiv_id)
  have hbcoef : (baseChartTestOneForm q k x).comp J = k y :=
    baseChartTestOneForm_inChart q k y hy
  have hbx (z : X) : baseChartTestOneForm q k x (J z) = k y z := DFunLike.congr_fun hbcoef z
  have hvec : (fun i : Fin 2 => J (![v,w] i)) = ![J v,J w] := by
    funext i
    fin_cases i <;> rfl
  change (descendedWedge h a b).val x (fun i => J (![v,w] i)) = _
  rw [hvec]
  have hsl := descendedWedge_principalTest_slice_eval ψ π κ h a b e
    (show B → X →L[ℝ] D from baseChartTestOneForm q k) hb p hp hgroup L hD (J v) (J w)
  rw [hxs] at hsl
  change Form.eval₂ (descendedWedge h a b).val x (J v) (J w) =
    Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y v w
  rw [pairedWedge_eval]
  refine hsl.trans ?_
  exact congrArg₂ (· - ·)
    (congrArg (κ (a.val p (L (J v)))) (hbx w))
    (congrArg (κ (a.val p (L (J w)))) (hbx v))

open Ch25BasicDescent

omit [IsManifold 𝓘(ℝ,X) ∞ B] in
theorem descendedWedge_principalTest_zero_of_coeff_zero
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ) (e : OpenPartialHomeomorph M (B × G))
    (c : B → X →L[ℝ] D) (hb : b.val = principalTestOneForm π e c)
    (x : B) (hx : c x = 0) :
    (descendedWedge h a b).val x = 0 := by
  obtain ⟨U,s,hU,hUix,hs,hπs⟩ := hπ.exists_localSmoothSection x
  have hsection := principalFormPullback_localSection hπ hU hs hπs (descendedWedge h a b).val x hUix
  rw [descendedWedge_pullback h a b] at hsection
  rw [← hsection]
  have hz : c (π (s x)) = 0 := (congrArg c (hπs x hUix)).trans hx
  have hb0 : (show E →L[ℝ] D from b.val (s x)) = 0 :=
    (congrArg (fun A : LieValuedOneForm E M D => (show E →L[ℝ] D from A (s x))) hb).trans
      (principalTestOneForm_zero_of_base_eq_zero (E := E) π e c (s x) hz)
  have hbz (v : E) : b.val (s x) v = 0 := DFunLike.congr_fun hb0 v
  apply ContinuousAlternatingMap.ext
  intro w
  let L : X →L[ℝ] E := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) s x
  change pairedWedge κ a.val b.val (s x) (fun i => L (w i)) = 0
  rw [show (fun i : Fin 2 => L (w i)) = ![L (w 0), L (w 1)] by funext i; fin_cases i <;> rfl]
  change Form.eval₂ (pairedWedge κ a.val b.val) (s x) (L (w 0)) (L (w 1)) = 0
  rw [pairedWedge_eval, hbz, hbz, map_zero, map_zero, sub_zero]

omit [IsManifold 𝓘(ℝ,X) ∞ B] in
theorem descendedWedge_principalTest_tsupport
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ) (e : OpenPartialHomeomorph M (B × G))
    (c : B → X →L[ℝ] D) (hb : b.val = principalTestOneForm π e c) :
    tsupport (show B → X [⋀^Fin 2]→L[ℝ] ℝ from (descendedWedge h a b).val) ⊆ tsupport c := by
  apply closure_mono
  intro x hx
  by_contra hc
  exact hx (descendedWedge_principalTest_zero_of_coeff_zero ψ π hπ κ h a b e c hb x (Function.notMem_support.mp hc))

#print axioms descendedWedge_principalTest_tsupport
#print axioms descendedWedge_principalTest_zero_of_coeff_zero
#print axioms descendedWedge_principalTest_chart_eval
end CannasHarness.Smooth.Ch25IntegratedWedge
