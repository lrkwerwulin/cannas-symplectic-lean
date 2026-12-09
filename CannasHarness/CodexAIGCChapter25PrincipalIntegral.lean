import CannasHarness.CodexAIGCChapter25PrincipalChartDensity

/-! Cannas §25.3, PDF166:b008–010, printed p.158.
Actual single-chart comparison for the oriented compact integral. -/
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

open Ch17HodgeOverlap Ch17TopFormChartIntegral Ch17CompactTopIntegral Ch17EuclideanStokes MeasureTheory

variable [T2Space B] [CompactSpace B]

local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem variationIntegral_principalTest_chart
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (ho : PositiveAtlas (l2Frame 1) B) (a b : differenceForms ψ)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hU : IsOpen U) (ht : e.target = U ×ˢ (Set.univ : Set G))
    (he : ContMDiffOn (𝓘(ℝ,X).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hbase : ∀ p ∈ e.source, (e p).1 = π p)
    (q : B) (k : X → X →L[ℝ] D)
    (hb : b.val = principalTestOneForm π e (baseChartTestOneForm q k))
    (hk : HasCompactSupport k)
    (hsub : tsupport k ⊆ (chartAt X q).target ∩ (chartAt X q).symm ⁻¹' U) :
    variationIntegral ho h a b =
      ∫ y in (chartAt X q).target ∩ (chartAt X q).symm ⁻¹' U,
        Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y e₀ e₁ ∂volume := by
  let c := chartAt X q
  let R := c.target ∩ c.symm ⁻¹' U
  let K := c.symm '' tsupport k
  let A := (descendedWedge h a b).val
  let g := baseChartTestOneForm q k
  let f : X → ℝ := fun y => Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y e₀ e₁
  have htarg : tsupport k ⊆ c.target := fun _ hy => (hsub hy).1
  obtain ⟨hK,hg⟩ := baseChartTestOneForm_tsupport q k hk htarg
  have hKsrc : K ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_target (htarg hy)
  have hKU : K ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hsub hy).2
  have hzero : ∀ z ∉ K, A z = 0 := by
    intro z hz
    have hz' : (show X →L[ℝ] D from g z) = 0 :=
      Function.notMem_support.mp (fun hz' => hz (hg (subset_closure hz')))
    exact descendedWedge_principalTest_zero_of_coeff_zero ψ π hπ κ h a b e
      (show B → X →L[ℝ] D from g) hb z hz'
  change compactTopIntegral (volume : Measure X) (l2Frame 1) A = _
  rw [compactTopIntegral_eq_singleChart _ (l2Frame 1) ho A (descendedWedge h a b).property q hK hKsrc hzero]
  unfold topFormChartIntegral
  change (∫ y in c.target, topFormCoefficient (l2Frame 1) A q y ∂volume) = ∫ y in R, f y ∂volume
  have hcoef (y : X) (hy : y ∈ c.target) :
      topFormCoefficient (l2Frame 1) A q y = f y := by
    have hbasis : (⇑(l2Frame 1) : Fin 2 → X) = ![e₀,e₁] := by
      funext i
      fin_cases i <;> simp [l2Frame, EuclideanSpace.basisFun_apply]
    unfold topFormCoefficient
    rw [hbasis]
    by_cases hyy : c.symm y ∈ U
    · exact descendedWedge_principalTest_chart_eval ψ π hπ κ h a b e U hU ht he hbase q k hb y hy hyy e₀ e₁
    · have hz := hzero (c.symm y) (fun hm => hyy (hKU hm))
      have hkb : k y = 0 := Function.notMem_support.mp
        (fun hyy' => hyy ((hsub (subset_closure hyy')).2))
      change ((A (c.symm y)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm y : X →L[ℝ] X)) ![e₀,e₁] = f y
      have hl : ((A (c.symm y)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm y : X →L[ℝ] X)) ![e₀,e₁] = 0 :=
        congrArg (fun M : X [⋀^Fin 2]→L[ℝ] ℝ => (M.compContinuousLinearMap
          (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm y : X →L[ℝ] X)) ![e₀,e₁]) hz
      have hr : f y = 0 := by
        change Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y e₀ e₁ = 0
        rw [pairedWedge_eval]
        have hk₀ : k y e₀ = 0 := DFunLike.congr_fun hkb e₀
        have hk₁ : k y e₁ = 0 := DFunLike.congr_fun hkb e₁
        let a₀ : X →L[ℝ] D := principalIdentityCoefficient e a.val q y
        change κ (a₀ e₀) (k y e₁) - κ (a₀ e₁) (k y e₀) = 0
        rw [hk₀,hk₁,map_zero,map_zero,sub_zero]
      exact hl.trans hr.symm
  have hzeroF (y : X) (hy : y ∉ R) : f y = 0 := by
    have hky : k y = 0 := Function.notMem_support.mp (fun hz => hy (hsub (subset_closure hz)))
    change Form.eval₂ (pairedWedge κ (principalIdentityCoefficient e a.val q) k) y e₀ e₁ = 0
    rw [pairedWedge_eval]
    have hk₀ : k y e₀ = 0 := DFunLike.congr_fun hky e₀
    have hk₁ : k y e₁ = 0 := DFunLike.congr_fun hky e₁
    let a₀ : X →L[ℝ] D := principalIdentityCoefficient e a.val q y
    change κ (a₀ e₀) (k y e₁) - κ (a₀ e₁) (k y e₀) = 0
    rw [hk₀,hk₁,map_zero,map_zero,sub_zero]
  calc
    _ = ∫ y in c.target, f y ∂volume := setIntegral_congr_fun c.open_target.measurableSet hcoef
    _ = ∫ y, f y ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hzeroF y (fun hr => hy hr.1))
    _ = ∫ y in R, f y ∂volume := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroF).symm

/-- A nonzero continuous coefficient on an actual identity-slice chart
has an admissible global test with strictly positive oriented integral. -/
theorem variationIntegral_exists_positive_of_localCoefficient
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hAd : IsAdInvariant (G := G) κ)
    (hκ : ∀ x, (∀ y, κ x y = 0) → x = 0)
    (ho : PositiveAtlas (l2Frame 1) B) (a : differenceForms ψ)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hU : IsOpen U) (hs : e.source = π ⁻¹' U)
    (ht : e.target = U ×ˢ (Set.univ : Set G))
    (hf : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,X).prod 𝓘(ℝ,D)) ∞ e e.source)
    (he : ContMDiffOn (𝓘(ℝ,X).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hbase : ∀ p ∈ e.source, (e p).1 = π p)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (q : B) (y : X)
    (hy : y ∈ (chartAt X q).target ∩ (chartAt X q).symm ⁻¹' U)
    (ha : ContinuousOn (show X → X →L[ℝ] D from principalIdentityCoefficient e a.val q)
      ((chartAt X q).target ∩ (chartAt X q).symm ⁻¹' U))
    (hn : (show X →L[ℝ] D from principalIdentityCoefficient e a.val q y) ≠ 0) :
    ∃ b : differenceForms ψ,
      0 < variationIntegral ho (hasPairedWedgeDescent_native ψ π hπ κ hAd) a b := by
  let c := chartAt X q
  let R := c.target ∩ c.symm ⁻¹' U
  have hR : IsOpen R := c.isOpen_inter_preimage_symm hU
  obtain ⟨b,hsm,hcomp,hsupp,_,hpos⟩ :=
    pairedWedge_local_integral_pos κ hκ (principalIdentityCoefficient e a.val q) y hR hy ha hn
  let k : X → X →L[ℝ] D := b
  let T := principalTestDifferenceFormOfChart ψ π hπ e U hs hf hg q k hsm hcomp hsupp
  refine ⟨T,?_⟩
  rw [variationIntegral_principalTest_chart ψ π hπ κ _ ho a T e U hU ht he hbase q k rfl hcomp hsupp]
  exact hpos

#print axioms variationIntegral_exists_positive_of_localCoefficient
#print axioms variationIntegral_principalTest_chart
end CannasHarness.Smooth.Ch25IntegratedWedge
