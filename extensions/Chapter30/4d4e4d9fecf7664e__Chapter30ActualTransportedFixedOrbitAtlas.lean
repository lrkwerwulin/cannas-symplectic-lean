import CannasHarness.Chapter30ActualTransportedPhysicalLevelAtlas

/-! Transport the native atlas of the *literal reference quotient*
by the actual fixed-level orbit homeomorphism. The true target
projection and its smooth local sections are then derived. No
atlas on the quotient of the full band is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth

variable {ι G F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "q₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "qt" => (bookBandOrbitClass G : Lt → Qt)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "Dtop" => (bookActualBandLayerOrbitHomeo P t)

/-- No supplied target quotient chart: this uses the previously
proved exact quotient topology and actual fixed-layer map. -/
@[implicit_reducible]
def bookActualTransportedFixedOrbitAtlas :
    ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+t.val)) :=
  Ch09TransportedAtlas.chartedSpace (bookActualBandLayerOrbitHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ H)

theorem book_actual_transported_fixed_orbit_manifold [IsManifold IH ∞ Q₀] :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    IsManifold IH ∞ Qt :=
  Ch09TransportedAtlas.manifold (bookActualBandLayerOrbitHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ H)

/-- The exact original quotient homeomorphism in its two smooth
directions, with the target atlas just constructed. -/
def bookActualTransportedFixedOrbitDiffeomorph :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    Diffeomorph IH IH Q₀ Qt ∞ := by
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  exact (Ch09TransportedAtlas.diffeomorph (bookActualBandLayerOrbitHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ H)).symm

theorem book_actual_transported_fixed_orbit_same_homeomorph :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    (bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P).toHomeomorph = Dtop :=
  rfl

theorem book_actual_transported_fixed_orbit_class (z : L₀) :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P (q₀ z) =
      qt (bookActualBandLayerHomeo P t z) :=
  rfl

theorem book_actual_transported_fixed_orbit_inverse_class (z : Lt) :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    (bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P).symm (qt z) =
      q₀ ((bookActualBandLayerHomeo P t).symm z) :=
  rfl

section Projection
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))

include A₀ in
/-- With the two transported atlases, the actual target orbit
class map is smooth and has genuine smooth local sections, obtained
from the actual sections of the fixed reference projection. -/
theorem book_actual_transported_fixed_orbit_projection :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    BookFixedOrbitProjection (E:=F) (F:=H) G (X:=Lt) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  have hClass (z : L₀) : d (q₀ z) = qt (e z) :=
    book_actual_transported_fixed_orbit_class t P z
  have hRead : qt = (d : Q₀ → Qt) ∘ q₀ ∘ (e.symm : Lt → L₀) := by
    funext y
    have h := hClass (e.symm y)
    rw [e.apply_symm_apply] at h
    exact h.symm
  refine ⟨?_,?_⟩
  · rw [hRead]
    exact d.contMDiff.comp (A₀.smoothClass.comp e.symm.contMDiff)
  · intro q
    obtain ⟨V,hV,s,hs,hS⟩ := A₀.localSection (d.symm q)
    let U : Opens Qt := ⟨(d.symm : Qt → Q₀) ⁻¹' V,
      V.2.preimage d.symm.continuous⟩
    let k : U → V := fun y => ⟨d.symm y.val,y.property⟩
    have hk : ContMDiff IH IH ∞ k := (ContMDiff.subtypeVal_comp_iff V k).mp
      (d.symm.contMDiff.comp contMDiff_subtype_val)
    refine ⟨U,hV,(e : L₀ → Lt) ∘ s ∘ k,
      e.contMDiff.comp (hs.comp hk),?_⟩
    intro y
    change qt (e (s (k y))) = y.val
    rw [← hClass,hS]
    exact d.apply_symm_apply y.val

end Projection
end Cannas.ActualBookNearbyFree
