import CannasHarness.Chapter24ActualDirectStagedDerivative

/-! The same actual original representative comparison has local
smooth inverses by the inverse function theorem, hence a global
diffeomorphism between the unchanged native quotients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Filter Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedDiffeomorph
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas

section IFT

variable {B J X Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  [TopologicalSpace Y] [ChartedSpace J Y] [IsManifold 𝓘(ℝ,J) ∞ Y]

local notation "IB" => 𝓘(ℝ,B)
local notation "IJ" => 𝓘(ℝ,J)

/-- The actual smooth native charts turn the differential into its
two chart conjugates. The exact checked split projection theorem with
zero-dimensional complement is the real inverse function theorem. -/
theorem native_localDiffeomorphAt_of_actual_mfderiv_bijective
    (f : X → Y) (hf : ContMDiff IB IJ ∞ f) (x : X)
    (hB : Bijective (mfderiv IB IJ f x : B →L[ℝ] J)) :
    IsLocalDiffeomorphAt IB IJ ∞ f x := by
  let Z := Fin 0 → ℝ
  have hZ : Module.finrank ℝ Z = 0 := Module.finrank_zero_of_subsingleton
  let Dx : X → B →L[ℝ] J := fun p ↦ mfderiv IB IJ f p
  have hDim : Module.finrank ℝ B = Module.finrank ℝ J + Module.finrank ℝ Z :=
    (LinearEquiv.ofBijective (Dx x).toLinearMap hB).finrank_eq.trans (by rw [hZ,Nat.add_zero])
  let c := actualCoverTargetChart (E := B) x
  let d := actualCoverTargetChart (E := J) (f x)
  let r : B → X := c.symm
  let dc : Y → J := d
  let g := dc ∘ (f ∘ r)
  let U := c.target ∩ (f ∘ r) ⁻¹' d.source
  have hx : x ∈ c.source := mem_chart_source B x
  have hcx : c x ∈ c.target := c.map_source hx
  have hxd : f x ∈ d.source := mem_chart_source J (f x)
  have hrx : r (c x) = x := c.left_inv hx
  have hfx : f (r (c x)) = f x := congrArg f hrx
  have hU : c x ∈ U := by
    refine ⟨hcx,?_⟩
    change f (r (c x)) ∈ d.source
    rw [hfx]
    exact hxd
  have hr : ContMDiffOn IB IB ∞ r c.target := c.symm.contMDiffOn
  have hfr : ContMDiffOn IB IJ ∞ (f ∘ r) c.target := hf.comp_contMDiffOn hr
  have ho : IsOpen U := hfr.continuousOn.isOpen_inter_preimage c.open_target d.open_source
  have hg : ContDiffOn ℝ ∞ g U :=
    (d.contMDiffOn.comp (hfr.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  let R := ((mdifferentiable_chart (I := IB) x).symm).mfderiv hcx
  let T := (mdifferentiable_chart (I := IJ) (f x)).mfderiv hxd
  let Dy : Y → J →L[ℝ] J := fun p ↦ mfderiv IJ IJ dc p
  have hrAt := (hr (c x) hcx).contMDiffAt (c.open_target.mem_nhds hcx)
  have hdAt : ContMDiffAt IJ IJ ∞ dc (f (r (c x))) :=
    (d.contMDiffOn _ hU.2).contMDiffAt (d.open_source.mem_nhds hU.2)
  have hfrAt : ContMDiffAt IB IJ ∞ (f ∘ r) (c x) := hf.contMDiffAt.comp _ hrAt
  have h₁ : (mfderiv IB IJ (f ∘ r) (c x) : B →L[ℝ] J) =
      (Dx (r (c x))).comp R.toContinuousLinearMap :=
    mfderiv_comp (c x) (hf.mdifferentiableAt (by simp)) (hrAt.mdifferentiableAt (by simp))
  have h₂ : (mfderiv IB IJ g (c x) : B →L[ℝ] J) =
      (Dy (f (r (c x)))).comp (mfderiv IB IJ (f ∘ r) (c x)) :=
    mfderiv_comp (c x) (hdAt.mdifferentiableAt (by simp)) (hfrAt.mdifferentiableAt (by simp))
  have hD : fderiv ℝ g (c x) = (T.toContinuousLinearMap).comp ((Dx x).comp R.toContinuousLinearMap) := by
    rw [← mfderiv_eq_fderiv]
    exact h₂.trans (congrArg₂ (fun (L : J →L[ℝ] J) (A : B →L[ℝ] J) ↦ L.comp A)
      (congrArg Dy hfx) (h₁.trans (congrArg (fun A : B →L[ℝ] J ↦ A.comp R.toContinuousLinearMap)
        (congrArg Dx hrx))))
  have hRg : Surjective (fderiv ℝ g (c x)) := by
    rw [hD]
    exact T.surjective.comp (hB.2.comp R.surjective)
  obtain ⟨b,hb,hbU,hbG⟩ :=
    exists_actual_CInfinity_split_projection_chart (K := Z) g U ho hg (c x) hU hRg hDim
  let ev : (J × Z) ≃L[ℝ] J := ContinuousLinearEquiv.prodUnique ℝ J Z
  let v := b.trans ev.toDiffeomorph.toPartialDiffeomorph
  let a := c.trans (v.trans d.symm)
  have hv : c x ∈ v.source := ⟨hb,mem_univ _⟩
  have hvEq (y : B) (hy : y ∈ v.source) : v y = g y := hbG y hy.1
  have hvT : v (c x) ∈ d.target := by
    rw [hvEq _ hv]
    exact d.map_source hU.2
  refine ⟨a,⟨hx,hv,hvT⟩,?_⟩
  intro z hz
  change f z = d.symm (v (c z))
  have hvz : c z ∈ v.source := hz.2.1
  have hzU : c z ∈ U := hbU hvz.1
  rw [hvEq _ hvz]
  exact ((d.left_inv hzU.2).trans (congrArg f (c.left_inv hz.1))).symm

end IFT

open Ch24ActualDirectZeroLevel Ch24ActualDirectOrbitAtlas Ch24ActualDirectToResidualZero
open Ch24ActualDirectStagedOrbitBijection Ch24ActualDirectStagedSmoothPullback
open Ch24ActualDirectStagedDerivative Ch24NativeNormalResidualDual
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowOrbitAtlas

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)
  (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

local notation "QD" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "FD" => NativeDirectOrbitModel D E
local notation "IFD" => 𝓘(ℝ,FD)
local notation "AD" => actualDirectOrbitChartedSpace ψ w μ hm hFree
local notation "MD" => actualDirectOrbitIsManifold ψ w μ hm hFree
local notation "qD" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "F₂" => NativeSecondWindowOrbitModel C E H
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "AQ₂" => actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
local notation "MQ₂" => actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ
local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree
local notation "f" => actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ

theorem actual_directStagedOrbitMap_localDiffeomorph :
    letI := AD
    letI := AQ₂
    IsLocalDiffeomorph IFD IF₂ ∞ f := by
  letI := AD
  letI := MD
  letI := AQ₂
  letI := MQ₂
  intro x
  exact native_localDiffeomorphAt_of_actual_mfderiv_bijective f
    (actual_directStagedOrbitMap_smooth ψ w μ hm N e hFree hN hψ) x
    (actual_directStagedOrbitMap_mfderiv_bijective ψ w μ hm N e hFree hN hψ x)

/-- The global inverse of the same pointwise bijection agrees with
every genuine local smooth inverse, on its actual open domain. -/
def actualDirectStagedOrbitDiffeomorph :
    letI := AD
    letI := AQ₂
    QD ≃ₘ⟮IFD,IF₂⟯ Q₂ := by
  letI := AD
  letI := AQ₂
  letI := MD
  letI := MQ₂
  let g := Equiv.ofBijective f (actual_directStagedOrbitMap_bijective ψ w μ hm N e hFree hN hψ)
  have hg : ContMDiff IF₂ IFD ∞ g.symm := by
    intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    have h := actual_directStagedOrbitMap_localDiffeomorph ψ w μ hm N e hFree hN hψ x
    change ContMDiffAt IF₂ IFD ∞ g.symm (f x)
    apply h.localInverse_contMDiffAt.congr_of_eventuallyEq
    filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    apply g.injective
    exact (g.apply_symm_apply z).trans hz.symm
  exact {
    toEquiv := g
    contMDiff_toFun := actual_directStagedOrbitMap_smooth ψ w μ hm N e hFree hN hψ
    contMDiff_invFun := hg }

theorem actual_directStagedOrbitDiffeomorph_coe :
    letI := AD
    letI := AQ₂
    (actualDirectStagedOrbitDiffeomorph ψ w μ hm N e hFree hN hψ : QD → Q₂) = f := rfl

theorem actual_directStagedOrbitDiffeomorph_projection :
    letI := AD
    letI := AQ₂
    (actualDirectStagedOrbitDiffeomorph ψ w μ hm N e hFree hN hψ : QD → Q₂) ∘ qD = q₂ ∘ t :=
  actual_directStagedOrbitMap_projection ψ w μ hm N e hFree hN hψ

#print axioms native_localDiffeomorphAt_of_actual_mfderiv_bijective
#print axioms actual_directStagedOrbitMap_localDiffeomorph
#print axioms actualDirectStagedOrbitDiffeomorph
#print axioms actual_directStagedOrbitDiffeomorph_coe
#print axioms actual_directStagedOrbitDiffeomorph_projection
end CannasHarness.Smooth.Ch24ActualDirectStagedDiffeomorph
