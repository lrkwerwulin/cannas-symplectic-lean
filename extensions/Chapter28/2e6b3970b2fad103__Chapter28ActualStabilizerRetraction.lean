import CannasHarness.Chapter28ActualOrbitReadoutKernel

/-! Actual smooth stabilizer correction from the genuine original-group
readout, and its native derivative on the literal orbit kernel. No Lie
atlas or exponential map on the actual stabilizer is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerRetraction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel

section GroupJet
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- Native multiplication at the ACTUAL group unit, in native tangent
coordinates: this is derived from the two unit identities. -/
theorem actual_group_mul_unit_jet (a b : D) :
    mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (1,1) (a,b) = a+b := by
  have hm : MDifferentiableAt ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (1,1) :=
    (contMDiff_mul (I := ID) (n := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (v := (a,b)) hm
  change mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (1,1) (a,b) =
    mfderiv ID ID (fun z : G ↦ z*1) 1 a + mfderiv ID ID (fun z : G ↦ 1*z) 1 b at h
  have hL : (fun z : G ↦ z*1) = id := funext mul_one
  have hR : (fun z : G ↦ 1*z) = id := funext one_mul
  change (mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (1,1) : (D × D) →L[ℝ] D) (a,b) = _ at h ⊢
  rw [hL,hR,mfderiv_id] at h
  exact h

end GroupJet

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p)

/-- Actual group-valued stabilizer correction. The stabilizer assertion
holds on the genuinely constructed original-group domain. -/
def actualStabilizerCorrector (g : G) : G := (F.sectionMap (F.readout g))⁻¹*g

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- It sends the original group unit to itself. -/
theorem actualStabilizerCorrector_one : actualStabilizerCorrector F 1 = 1 := by
  simp only [actualStabilizerCorrector,F.readout_one,F.section_center,inv_one,one_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Genuine smoothness on the original readout domain, not an assumed
smoothness of a map into an unconstructed subgroup manifold. -/
theorem actualStabilizerCorrector_smoothOn :
    ContMDiffOn ID ID ∞ (actualStabilizerCorrector F) F.domain :=
  (F.section_smooth.comp F.readout_smooth F.readout_maps).inv.mul contMDiffOn_id

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The output is in the ACTUAL full stabilizer, not just its identity
component or a declared abstract subgroup. -/
theorem actualStabilizerCorrector_fixes (g : G) (hg : g ∈ F.domain) :
    ψ.action (actualStabilizerCorrector F g) p = p := by
  change ψ.action ((F.sectionMap (F.readout g))⁻¹*g) p = p
  rw [ψ.mul,F.orbit_factor g hg,← ψ.mul,inv_mul_cancel,ψ.one]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The correction really retracts every nearby member of the ACTUAL
stabilizer; this is not merely pointwise membership of its output. -/
theorem actualStabilizerCorrector_retracts (g : G) (hg : g ∈ F.domain)
    (hgp : ψ.action g p = p) : actualStabilizerCorrector F g = g := by
  have hr : F.readout g = F.center := by
    rw [← F.readout_one]
    apply (F.fibers_exact g hg 1 F.domain_one).mpr
    rw [hgp,ψ.one]
  simp only [actualStabilizerCorrector,hr,F.section_center,inv_one,one_mul]

/-- The actual correction has identity native derivative on every
literal original orbit-kernel direction. No subgroup tangent is assumed. -/
theorem actualStabilizerCorrector_kernel_jet (b : D)
    (hb : b ∈ nativeOrbitKernel (ψ := ψ) (p := p)) :
    mfderiv ID ID (actualStabilizerCorrector F) 1 b = b := by
  let s : G → G := fun g ↦ F.sectionMap (F.readout g)
  let a : G → G := fun g ↦ (s g)⁻¹
  have hs0 : s 1 = 1 := by change F.sectionMap (F.readout 1) = 1; rw [F.readout_one,F.section_center]
  have hs : ContMDiffAt ID ID ∞ s 1 := by
    have hh := actualSection_smoothAt F
    rw [← F.readout_one] at hh
    exact hh.comp 1 (actualReadout_smoothAt F)
  have ha : ContMDiffAt ID ID ∞ a 1 := hs.inv
  have ha0 : a 1 = 1 := by change (s 1)⁻¹ = 1; rw [hs0,inv_one]
  have hReadKill : mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b = 0 := by
    change b ∈ (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1).ker
    rw [actualReadout_kernel F]
    exact hb
  have hSJet := mfderiv_comp (1 : G)
    (show MDifferentiableAt 𝓘(ℝ,F.parameter) ID F.sectionMap (F.readout 1) from
      F.readout_one.symm ▸ (actualSection_smoothAt F).mdifferentiableAt (by simp))
    ((actualReadout_smoothAt F).mdifferentiableAt (by simp))
  have hAJet := mfderiv_comp (1 : G)
    ((contMDiff_inv ID ∞).mdifferentiableAt (x := s 1) (by simp))
    (hs.mdifferentiableAt (by simp))
  have hAkill : mfderiv ID ID a 1 b = 0 := by
    change (mfderiv ID ID ((fun g : G ↦ g⁻¹) ∘ s) 1 : D →L[ℝ] D) b = 0
    change (mfderiv ID ID ((fun g : G ↦ g⁻¹) ∘ s) 1 : D →L[ℝ] D) =
      (mfderiv ID ID (fun g : G ↦ g⁻¹) (s 1)).comp (mfderiv ID ID s 1) at hAJet
    rw [hAJet]
    change mfderiv ID ID (fun g : G ↦ g⁻¹) (s 1) (mfderiv ID ID s 1 b) = 0
    change (mfderiv ID ID s 1 : D →L[ℝ] D) =
      (mfderiv 𝓘(ℝ,F.parameter) ID F.sectionMap (F.readout 1)).comp
        (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1) at hSJet
    rw [hSJet]
    change mfderiv ID ID (fun g : G ↦ g⁻¹) (s 1)
      (mfderiv 𝓘(ℝ,F.parameter) ID F.sectionMap (F.readout 1)
        (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b)) = 0
    rw [hReadKill,map_zero,map_zero]
  have hPair := mfderiv_prodMk (ha.mdifferentiableAt (by simp)) (mdifferentiableAt_id (I := ID))
  have hm : MDifferentiableAt ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (a 1,1) := by
    rw [ha0]
    exact (contMDiff_mul (I := ID) (n := ∞)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (f := fun g : G ↦ (a g,g)) (1 : G) hm
    ((ha.mdifferentiableAt (by simp)).prodMk (mdifferentiableAt_id (I := ID)))
  change (mfderiv ID ID ((fun z : G × G ↦ z.1*z.2) ∘ (fun g : G ↦ (a g,g))) 1 : D →L[ℝ] D) b = b
  change (mfderiv ID ID ((fun z : G × G ↦ z.1*z.2) ∘ (fun g : G ↦ (a g,g))) 1 : D →L[ℝ] D) =
    (mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (a 1,1)).comp
      (mfderiv ID ((ID).prod ID) (fun g : G ↦ (a g,g)) 1) at hComp
  rw [hComp]
  change mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (a 1,1)
    (mfderiv ID ((ID).prod ID) (fun g : G ↦ (a g,g)) 1 b) = b
  change (mfderiv ID ((ID).prod ID) (fun g : G ↦ (a g,g)) 1 : D →L[ℝ] (D × D)) =
    (mfderiv ID ID a 1).prod (mfderiv ID ID (id : G → G) 1) at hPair
  rw [hPair]
  change mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (a 1,1)
    (mfderiv ID ID a 1 b,mfderiv ID ID (id : G → G) 1 b) = b
  rw [hAkill,mfderiv_id]
  change (mfderiv ((ID).prod ID) ID (fun z : G × G ↦ z.1*z.2) (a 1,1) : (D × D) →L[ℝ] D) (0,b) = b
  have hBase := congrArg (fun g : G ↦ (mfderiv ((ID).prod ID) ID
    (fun z : G × G ↦ z.1*z.2) (g,1) : (D × D) →L[ℝ] D) (0,b)) ha0
  exact hBase.trans (by simpa only [zero_add] using actual_group_mul_unit_jet (G := G) (0 : D) b)

end CannasHarness.Chapter28ActualStabilizerRetraction
