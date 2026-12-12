import CannasHarness.Chapter28CanonicalAnnSymplecticPullback

/-! Native zero-group-section exterior identity for the ACTUAL original
G product. This proves a whole group-group slot and does not assume a
Maurer-Cartan formula or an unrelated additive group model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeProductZeroSection
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28NativeProductCoframePotential
variable {D S G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×S) := nativeProductChartedSpace
local instance productManifold : IsManifold IX ∞ (G×S) := by
  have h : IsManifold ((ID).prod 𝓘(ℝ,S)) ∞ (G×S) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ S] [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Actual native zero-section differential. -/
theorem nativeZeroGroup_jet (g : G) :
    (mfderiv ID IX (fun h : G ↦ (h,(0 : S))) g : D →L[ℝ] X) = ContinuousLinearMap.inl ℝ D S := by
  have hId : MDifferentiableAt ID ID (fun h : G ↦ h) g := mdifferentiableAt_id
  have hConst : MDifferentiableAt ID 𝓘(ℝ,S) (fun _ : G ↦ (0 : S)) g := mdifferentiableAt_const
  have h := mfderiv_prodMk hId hConst
  change (mfderiv ID ((ID).prod 𝓘(ℝ,S)) (fun h : G ↦ (h,(0 : S))) g : D →L[ℝ] X) = _ at h
  have hIdJet : (mfderiv ID ID (fun h : G ↦ h) g : D →L[ℝ] D) = ContinuousLinearMap.id ℝ D := by
    exact mfderiv_id
  have hConstJet : (mfderiv ID 𝓘(ℝ,S) (fun _ : G ↦ (0 : S)) g : D →L[ℝ] S) = 0 := by
    exact mfderiv_const
  change (mfderiv ID IX (fun h : G ↦ (h,(0 : S))) g : D →L[ℝ] X) =
    (mfderiv ID ID (fun h : G ↦ h) g).prod (mfderiv ID 𝓘(ℝ,S) (fun _ : G ↦ (0 : S)) g) at h
  exact h.trans (by rw [hIdJet,hConstJet];rfl)

omit [FiniteDimensional ℝ D] [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal exterior derivative of the zero one-form on the original G. -/
theorem nativeGroup_exterior_zero : Form.exteriorDerivative (0 : Form D G 1) = 0 := by
  funext g
  have hc : Form.inChart (0 : Form D G 1) g = 0 := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  simp only [Form.exteriorDerivative,hc]
  apply ContinuousAlternatingMap.ext
  intro vs
  simp [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ S] in
/-- Original-product potential with zero coefficient has zero exterior
on TWO arbitrary group tangent directions along its actual zero section. -/
theorem nativeProductLeftPotential_exterior_group_zero
    (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m) (h0 : m 0 = 0)
    (g : G) (u v : D) :
    (nativeProductLeftPotential m).exteriorDerivative (g,0) ![(u,0),(v,0)] = 0 := by
  let i : G → G×S := fun h ↦ (h,0)
  have hi : ContMDiff ID IX ∞ i := by
    have h : ContMDiff ID ((ID).prod 𝓘(ℝ,S)) ∞ (fun h : G ↦ (h,(0 : S))) :=
      contMDiff_id.prodMk contMDiff_const
    convert! h using 1
    exact modelWithCornersSelf_prod
  have hPull : Form.pullback (E := D) (F := X) i (nativeProductLeftPotential m) = 0 := by
    funext h
    apply ContinuousAlternatingMap.ext
    intro vs
    change m 0 (CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframe (D := D) h
      ((mfderiv ID IX i h (vs 0)).1)) = 0
    rw [h0]
    rfl
  have hNat := exteriorDerivative_pullback_onOpen i isOpen_univ hi.contMDiffOn
    (nativeProductLeftPotential m) (nativeProductLeftPotential_smooth m hm) g (mem_univ _)
  rw [hPull,nativeGroup_exterior_zero] at hNat
  have he := congrArg (fun A : D [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u,v]) hNat
  have hJet := nativeZeroGroup_jet (D := D) (S := S) g
  have ht : (mfderiv ID IX i g : D →L[ℝ] X) ∘ ![u,v] = ![(u,0),(v,0)] := by
    funext j
    fin_cases j <;> exact congrArg (fun A : D →L[ℝ] X ↦ A _) hJet
  change 0 = (nativeProductLeftPotential m).exteriorDerivative (g,0)
    ((mfderiv ID IX i g : D →L[ℝ] X) ∘ ![u,v]) at he
  exact (congrArg ((nativeProductLeftPotential m).exteriorDerivative (g,0)) ht).symm.trans he.symm

end CannasHarness.Chapter28NativeProductZeroSection
