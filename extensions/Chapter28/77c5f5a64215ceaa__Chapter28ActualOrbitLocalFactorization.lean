import CannasHarness.Chapter28ActualConstantRankFiberBridge
import CannasHarness.Chapter28ReducedOrbitTangentProduct

/-! Native original-group local factorization modulo the ACTUAL full
stabilizer, from a proved constant-rank fiber bridge. No native Lie
structure on the stabilizer and no local factorization are supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28ActualConstantRankFiberBridge
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- An actually constructed local original orbit readout/section and
factorization by native stabilizer elements. No full transverse tube or
smooth quotient atlas is hidden in this record. -/
structure ActualOrbitLocalFactorization (ψ : SmoothAction D G E M) (p : M) where
  parameter : Submodule ℝ E
  center : parameter
  domain : Set G
  parameterDomain : Set parameter
  readout : G → parameter
  sectionMap : parameter → G
  targetReadout : E →L[ℝ] parameter
  readout_formula : ∀ g ∈ domain, readout g = targetReadout (chartAt E p (ψ.action g p))
  domain_open : IsOpen domain
  domain_one : (1 : G) ∈ domain
  parameters_open : IsOpen parameterDomain
  parameters_center : center ∈ parameterDomain
  readout_one : readout 1 = center
  section_center : sectionMap center = 1
  readout_maps : MapsTo readout domain parameterDomain
  section_maps : MapsTo sectionMap parameterDomain domain
  readout_smooth : ContMDiffOn J 𝓘(ℝ,parameter) ∞ readout domain
  section_smooth : ContMDiffOn 𝓘(ℝ,parameter) J ∞ sectionMap parameterDomain
  readout_section : ∀ a ∈ parameterDomain, readout (sectionMap a) = a
  orbit_factor : ∀ g ∈ domain, ψ.action g p = ψ.action (sectionMap (readout g)) p
  fibers_exact : ∀ g ∈ domain, ∀ k ∈ domain,
    readout g = readout k ↔ ψ.action g p = ψ.action k p
  group_factor : ∀ g ∈ domain, ∃ h : ↥(ψ.stabilizer p), g = sectionMap (readout g) * h.val

/-- RAW actual native smooth action at ANY original point: construct a
local smooth orbit section, exact orbit fibers/readout and factorization
by the actual full stabilizer. No freeness, compactness, subgroup Lie
atlas or supplied normal form is assumed. -/
theorem exists_actual_original_orbit_local_factorization (ψ : SmoothAction D G E M) (p : M) :
    Nonempty (ActualOrbitLocalFactorization ψ p) := by
  let c := chartAt D (1 : G)
  let b := chartAt E p
  let o : G → M := fun g ↦ ψ.action g p
  let f : G → E := b ∘ o
  let F : D → E := f ∘ c.symm
  let O : Set D := c.target ∩ (o ∘ c.symm) ⁻¹' b.source
  let x := c (1 : G)
  have hc : (1 : G) ∈ c.source := mem_chart_source D 1
  have hcx : c.symm x = 1 := c.left_inv hc
  have ho : ContMDiff J I ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hcs : ContMDiffOn J J ∞ c.symm c.target := contMDiffOn_chart_symm
  have hOS : ContMDiffOn J I ∞ (o ∘ c.symm) c.target := ho.comp_contMDiffOn hcs
  have hO : IsOpen O := hOS.continuousOn.isOpen_inter_preimage c.open_target b.open_source
  have hx : x ∈ O := by
    refine ⟨c.map_source hc,?_⟩
    change ψ.action (c.symm x) p ∈ b.source
    rw [hcx,ψ.one]
    exact mem_chart_source E p
  have hbSmooth : ContMDiffOn I 𝓘(ℝ,E) ∞ b b.source := contMDiffOn_chart
  have hF : ContDiffOn ℝ ∞ F O :=
    (hbSmooth.comp (hOS.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  have hcD : c.MDifferentiable J J := mdifferentiable_chart (1 : G)
  have hbD : b.MDifferentiable I I := mdifferentiable_chart p
  let S (g : G) : D →L[ℝ] E := mfderiv J 𝓘(ℝ,E) f g
  have hRankIn (y : D) (hy : y ∈ O) :
      Module.finrank ℝ (fderiv ℝ F y).range = Module.finrank ℝ (S (c.symm y)).range := by
    let B : D ≃L[ℝ] D := hcD.symm.mfderiv hy.1
    have hfd : MDifferentiableAt J 𝓘(ℝ,E) f (c.symm y) :=
      (hbD.mdifferentiableAt hy.2).comp (c.symm y) (ho.mdifferentiableAt (by simp))
    have hd := mfderiv_comp y hfd (hcD.mdifferentiableAt_symm hy.1)
    change (mfderiv J 𝓘(ℝ,E) F y : D →L[ℝ] E) = (S (c.symm y)).comp B.toContinuousLinearMap at hd
    rw [mfderiv_eq_fderiv] at hd
    rw [hd]
    change Module.finrank ℝ ((S (c.symm y)).toLinearMap.comp B.toLinearEquiv.toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hRank (y : D) (hy : y ∈ O) :
      Module.finrank ℝ (fderiv ℝ F y).range = Module.finrank ℝ (fderiv ℝ F x).range := by
    rw [hRankIn y hy,hRankIn x hx,hcx]
    exact nativeOrbitInChart_constantRank ψ p (c.symm y) hy.2
  obtain ⟨P,U,A,liftD,hU,hxU,hUO,hA,hAx,hLC,hLM,hLS,hFact,hRead⟩ :=
    exists_actual_constantRank_local_factorization F O hO x hx hF hRank
  let R := (fderiv ℝ F x).range
  let UG : Set G := c.source ∩ c ⁻¹' U
  let w : G → R := fun g ↦ P (b (o g))
  let s : R → G := fun a ↦ c.symm (liftD a)
  let a0 : R := P (F x)
  have hUG : IsOpen UG := c.continuousOn.isOpen_inter_preimage c.open_source hU
  have h1U : (1 : G) ∈ UG := ⟨hc,hxU⟩
  have hW1 : w 1 = a0 := by
    change P (b (o 1)) = P (b (o (c.symm x)))
    rw [hcx]
  have hS0 : s a0 = 1 := by change c.symm (liftD (P (F x))) = 1; rw [hLC,hcx]
  have hSM : MapsTo s A UG := by
    intro a ha
    have hl := hLM ha
    have ht : liftD a ∈ c.target := (hUO hl).1
    exact ⟨c.map_target ht,by change c (c.symm (liftD a)) ∈ U; rw [c.right_inv ht]; exact hl⟩
  have hSource (g : G) (hg : g ∈ UG) : o g ∈ b.source := by
    have hh := (hUO hg.2).2
    change o (c.symm (c g)) ∈ b.source at hh
    rwa [c.left_inv hg.1] at hh
  have hFG (g : G) (hg : g ∈ UG) : F (c g) = b (o g) := by
    change b (o (c.symm (c g))) = b (o g)
    rw [c.left_inv hg.1]
  have hWM : MapsTo w UG A := by
    intro g hg
    have hh := (hFact (c g) hg.2).1
    rwa [hFG g hg] at hh
  have hS : ContMDiffOn 𝓘(ℝ,R) J ∞ s A :=
    hcs.comp hLS.contMDiffOn (fun a ha ↦ (hUO (hLM ha)).1)
  have hW : ContMDiffOn J 𝓘(ℝ,R) ∞ w UG :=
    P.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart.comp ho.contMDiffOn hSource)
  have hReadG (a : R) (ha : a ∈ A) : w (s a) = a := hRead a ha
  have hFactor (g : G) (hg : g ∈ UG) : o g = o (s (w g)) := by
    apply b.injOn (hSource g hg) (hSource _ (hSM (hWM hg)))
    have hh := (hFact (c g) hg.2).2
    rw [hFG g hg] at hh
    exact hh
  refine ⟨{
    parameter := R
    center := a0
    domain := UG
    parameterDomain := A
    readout := w
    sectionMap := s
    targetReadout := P
    readout_formula := fun _ _ ↦ rfl
    domain_open := hUG
    domain_one := h1U
    parameters_open := hA
    parameters_center := hAx
    readout_one := hW1
    section_center := hS0
    readout_maps := hWM
    section_maps := hSM
    readout_smooth := hW
    section_smooth := hS
    readout_section := hReadG
    orbit_factor := hFactor
    fibers_exact := ?_
    group_factor := ?_ }⟩
  · intro g hg k hk
    refine ⟨fun h ↦ (hFactor g hg).trans ((congrArg (fun a : R ↦ o (s a)) h).trans (hFactor k hk).symm),?_⟩
    exact congrArg (fun q : M ↦ P (b q))
  · intro g hg
    let h := (s (w g))⁻¹*g
    have hh : ψ.action h p = p := by
      change ψ.action ((s (w g))⁻¹*g) p = p
      rw [ψ.mul]
      change ψ.action ((s (w g))⁻¹) (o g) = p
      rw [hFactor g hg]
      change ψ.action ((s (w g))⁻¹) (ψ.action (s (w g)) p) = p
      rw [← ψ.mul,inv_mul_cancel,ψ.one]
    refine ⟨⟨h,hh⟩,?_⟩
    change g = s (w g) * ((s (w g))⁻¹*g)
    simp only [← mul_assoc,mul_inv_cancel,one_mul]

end CannasHarness.Chapter28ActualOrbitLocalFactorization
