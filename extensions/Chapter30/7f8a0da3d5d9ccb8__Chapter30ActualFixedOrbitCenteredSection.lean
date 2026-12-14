import CannasHarness.Chapter30ActualFixedOrbitProjectionCalculus

/-! Center a genuine native local section of the literal quotient
through the actual chosen orbit representative. This uses the
true action, not a supplied smooth transition or choice of phase. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable (G : Type*) [Group G] {E H X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)

/-- A native section of the actual class projection, centered at
the given representative rather than at a chosen translate. -/
structure BookActualCenteredOrbitSection (x : X) where
  base : Opens Q
  memCenter : p x ∈ base
  lift : base → X
  smooth : ContMDiff IQ IX ∞ lift
  projection : ∀ b : base, p (lift b) = b.val
  center : lift ⟨p x,memCenter⟩ = x

omit [TopologicalSpace X] in
theorem book_actual_fixed_orbit_class_smul (g : G) (x : X) : p (g • x) = p x :=
  (book_band_orbit_class_eq_iff G (g • x) x).mpr ⟨g,rfl⟩

/-- Translate the actual local section by the one actual group
element carrying its center to the specified representative. -/
theorem book_actual_fixed_orbit_centered_section
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X))
    (hS : ∀ g : G, ContMDiff IX IX ∞ (fun z : X => g • z)) (x : X) :
    Nonempty (BookActualCenteredOrbitSection (E:=E) (H:=H) G x) := by
  obtain ⟨U,hU,s,hs,hP⟩ := A.localSection (p x)
  let q : U := ⟨p x,hU⟩
  have hq : p x = p (s q) := (hP q).symm
  obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff G x (s q)).mp hq
  refine ⟨⟨U,hU,(fun b => g • s b),(hS g).comp hs,?_,hg⟩⟩
  intro b
  exact (book_actual_fixed_orbit_class_smul G g (s b)).trans (hP b)

variable {G} {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
namespace BookActualCenteredOrbitSection

/-- A total representative of the chart germ, with arbitrary
constant value outside its original open base. -/
def germ (q : Q) : X := by
  classical
  exact if h : q ∈ S.base then S.lift ⟨q,h⟩ else x

theorem germ_on_base (q : S.base) : S.germ q.val = S.lift q :=
  dif_pos q.property

theorem germ_center : S.germ (p x) = x :=
  (S.germ_on_base ⟨p x,S.memCenter⟩).trans S.center

theorem germ_smooth_at :
    ContMDiffAt IQ IX ∞ S.germ (p x) := by
  let q : S.base := ⟨p x,S.memCenter⟩
  have hOn : (fun z : S.base => S.germ z.val) = S.lift :=
    funext S.germ_on_base
  have hg : ContMDiffAt IQ IX ∞ (fun z : S.base => S.germ z.val) q := by
    rw [hOn]
    exact S.smooth q
  exact contMDiffAt_subtype_iff.mp hg

theorem germ_projection :
    p ∘ S.germ =ᶠ[𝓝 (p x)] id := by
  filter_upwards [S.base.isOpen.mem_nhds S.memCenter] with q hq
  change p (S.germ q) = q
  exact (congrArg p (S.germ_on_base ⟨q,hq⟩)).trans (S.projection ⟨q,hq⟩)

end BookActualCenteredOrbitSection
end Cannas.ActualBookNearbyFree
