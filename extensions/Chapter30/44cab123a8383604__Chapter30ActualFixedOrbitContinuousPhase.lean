import CannasHarness.Chapter30ActualFixedOrbitCenteredSection
import Mathlib.Topology.Maps.Proper.Basic

/-! The continuous phase is uniquely recovered in the original
compact free action, on the exact saturated inverse image of
the actual local base. No native smoothness of phase is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
variable {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)

/-- The actual saturated inverse image of this original chart's base. -/
def saturation : Opens X :=
  ⟨p ⁻¹' S.base,S.base.isOpen.preimage (book_band_orbit_class_continuous G)⟩

theorem mem_saturation (z : X) : z ∈ S.saturation ↔ p z ∈ S.base := Iff.rfl

/-- The original class map with the actual base range property. -/
def baseReadout (z : S.saturation) : S.base := ⟨p z.val,z.property⟩

theorem base_readout_continuous : Continuous S.baseReadout :=
  ((book_band_orbit_class_continuous G).comp continuous_subtype_val).subtype_mk
    (fun z => z.property)

def phaseMap (z : G × S.base) : S.saturation :=
  ⟨z.1 • S.lift z.2,by
    change p (z.1 • S.lift z.2) ∈ S.base
    rw [book_actual_fixed_orbit_class_smul,S.projection]
    exact z.2.property⟩

theorem phase_map_base (z : G × S.base) : S.baseReadout (S.phaseMap z) = z.2 := by
  apply Subtype.ext
  exact (book_actual_fixed_orbit_class_smul G z.1 (S.lift z.2)).trans (S.projection z.2)

variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)

include hFree in
/-- The uniquely determined true phase of any original point in
the whole saturated preimage. Both existence and uniqueness are
derived from the original orbit quotient and actual freeness. -/
theorem phase_witness (z : S.saturation) : ∃! g : G, g • S.lift (S.baseReadout z) = z.val := by
  obtain ⟨a,ha⟩ := (book_band_orbit_class_eq_iff G z.val (S.lift (S.baseReadout z))).mp
    (S.projection (S.baseReadout z)).symm
  refine ⟨a,ha,?_⟩
  intro b hb
  have hab : (a⁻¹*b) • S.lift (S.baseReadout z) = S.lift (S.baseReadout z) := by
    rw [mul_smul,hb,← ha,inv_smul_smul]
  have e := hFree _ _ hab
  calc
    b = a*(a⁻¹*b) := by simp
    _ = a := by rw [e,mul_one]

def phase (z : S.saturation) : G := Classical.choose (S.phase_witness hFree z).exists

theorem phase_spec (z : S.saturation) :
    S.phase hFree z • S.lift (S.baseReadout z) = z.val :=
  Classical.choose_spec (S.phase_witness hFree z).exists

theorem phase_unique (z : S.saturation) (g : G)
    (hg : g • S.lift (S.baseReadout z) = z.val) : g = S.phase hFree z :=
  (S.phase_witness hFree z).unique hg (S.phase_spec hFree z)

theorem phase_center :
    S.phase hFree ⟨x,S.memCenter⟩ = 1 := by
  refine (S.phase_unique hFree ⟨x,S.memCenter⟩ 1 ?_).symm
  exact (one_smul G _).trans S.center

section CompactAction
variable [TopologicalSpace G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]

/-- Compactness of the actual group makes its recovered phase
continuous: the graph is a closed equality in the original level. -/
theorem phase_continuous : Continuous (S.phase hFree) := by
  rw [continuous_iff_isClosed]
  intro C hC
  let F : Set (G × S.saturation) :=
    {u | u.1 • S.lift (S.baseReadout u.2) = u.2.val}
  have hLift : Continuous (S.lift ∘ S.baseReadout) :=
    S.smooth.continuous.comp S.base_readout_continuous
  have hF : IsClosed F := isClosed_eq (continuous_fst.smul (hLift.comp continuous_snd))
    (continuous_subtype_val.comp continuous_snd)
  have hP : IsClosed (Prod.snd '' (F ∩ Prod.fst ⁻¹' C)) :=
    isClosedMap_snd_of_compactSpace _ (hF.inter (hC.preimage continuous_fst))
  have hE : Prod.snd '' (F ∩ Prod.fst ⁻¹' C) = (S.phase hFree) ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨⟨g,b⟩,⟨hb,hg⟩,rfl⟩
      have h := S.phase_unique hFree b g hb
      change S.phase hFree b ∈ C
      exact h ▸ hg
    · intro hz
      exact ⟨(S.phase hFree z,z),⟨S.phase_spec hFree z,hz⟩,rfl⟩
  exact hE ▸ hP

/-- The positive actual phase action and its true inverse,
on the whole original open saturated preimage. -/
def phaseHomeomorph : G × S.base ≃ₜ S.saturation where
  toFun := S.phaseMap
  invFun z := (S.phase hFree z,S.baseReadout z)
  left_inv z := by
    apply Prod.ext
    · apply (S.phase_unique hFree (S.phaseMap z) z.1 ?_).symm
      rw [S.phase_map_base]
      rfl
    · exact S.phase_map_base z
  right_inv z := Subtype.ext (S.phase_spec hFree z)
  continuous_toFun := ((continuous_fst.smul (S.smooth.continuous.comp continuous_snd))).subtype_mk
    (fun z => (S.phaseMap z).property)
  continuous_invFun := (S.phase_continuous hFree).prodMk S.base_readout_continuous

end CompactAction
end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
