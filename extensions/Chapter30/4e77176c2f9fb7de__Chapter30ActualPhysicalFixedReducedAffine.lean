import CannasHarness.Chapter30ActualPhysicalFixedCouplingRestriction

/-! The finite-rank fixed-level comparison, on the literal original
orbit quotients. Every local section is for the actual class map;
the two ambient restriction identities are those of the individual
reductions. No smooth atlas on the full band quotient is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F F' H H' M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι} {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IFt" => 𝓘(ℝ,F')
local notation "IH" => 𝓘(ℝ,H)
local notation "IHt" => 𝓘(ℝ,H')
variable [ChartedSpace F ↥(bookMomentLevelAction μ hInv c)] [ChartedSpace F' ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))] [ChartedSpace H (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))] [ChartedSpace H' (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))]
  (P : BookActualMomentBandHomeo μ hInv c r)
local instance : ChartedSpace (F×(BookActualClockCoordinates ι)) (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) := prodChartedSpace F (↥(bookMomentLevelAction μ hInv c))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
variable (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=↥(bookMomentLevelAction μ hInv c)))
  (At : BookFixedOrbitProjection (E:=F') (F:=H') G (X:=↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))))

/-- Use the original smooth-lift property of the second literal regular
level, to the ambient restriction of the actual comparison map.
No smoothness of the descended quotient map is assumed. -/
theorem book_actual_physical_forward_regular_level_smooth
    {Ω : BookNativeTwoForm E M} {α : ι → ↥(bookMomentLevelAction μ hInv c) → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c)}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv c) → M) Ω) α κ)
    (liftLevel : ∀ f : ↥(bookMomentLevelAction μ hInv c) → ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))), ContMDiff IF IE ∞ ((Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M) ∘ f) → ContMDiff IF IFt ∞ f) :
    ContMDiff IF IFt ∞ (bookActualBandLayerHomeo P t) := by
  apply liftLevel
  change ContMDiff IF IE ∞ ((bookActualPhysicalBandAmbient P) ∘ (fun z : ↥(bookMomentLevelAction μ hInv c) => (z,t)))
  have hSlice : ContMDiff IF 𝓘(ℝ,F×(BookActualClockCoordinates ι)) ∞ (fun z : ↥(bookMomentLevelAction μ hInv c) => (z,t)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  exact K.smoothPhysical.comp hSlice

/-- The actual backwards map is the first coordinate of the true
band inverse after the inclusion of this very fixed level into the
open band. Smoothness of that inclusion follows from the smooth
ambient inclusion and the actual open-subtype chart. -/
theorem book_actual_physical_backward_regular_level_smooth
    (hμ : Continuous μ) (hit : ContMDiff IFt IE ∞ (Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M))
    (hInverseFirst :
      let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1)) :
    ContMDiff IFt IF ∞ (bookActualBandLayerHomeo P t).symm := by
  let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
  let j : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → U := bookActualBandLayerIncl t
  have hj : ContMDiff IFt IE ∞ j :=
    (ContMDiff.subtypeVal_comp_iff U j).mp hit
  have hInvNative : ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1) := hInverseFirst
  exact hInvNative.comp hj

/-- Smoothness inputs on the two actual fixed-level maps only. The
two preceding lemmas supply these from the original native inclusions
and actual ambient band maps when those are available. -/
structure BookActualPhysicalLayerSmoothness : Prop where
  forward : ContMDiff IF IFt ∞ (bookActualBandLayerHomeo P t)
  inverse : ContMDiff IFt IF ∞ (bookActualBandLayerHomeo P t).symm

/-- The data of the actual individual nonreference reduction. Its
form is related to the original inclusion, not to a band model. -/
structure BookActualTargetLevelReductionTensor
    (Ω : BookNativeTwoForm E M) (ωt : BookNativeTwoForm H' (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) : Prop where
  inclusionSmooth : ContMDiff IFt IE ∞ (Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M)
  pullbackEq : bookNativeTwoPullback (E:=F') (F:=H') (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ωt =
    bookNativeTwoPullback (E:=F') (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M) Ω

variable (S : BookActualPhysicalLayerSmoothness (F:=F) (F':=F') t P)
include A₀ At S

/-- The actual fixed level restriction descended to the two literal
original quotient atlases. Not a smooth total-band quotient. -/
def bookActualPhysicalReducedDiffeomorph : Diffeomorph IH IHt (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)) (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))) ∞ :=
  bookActualFixedOrbitDiffeomorph (G:=G) (E₀:=F) (E₁:=F') (F₀:=H) (F₁:=H') (X₀:=↥(bookMomentLevelAction μ hInv c)) (X₁:=↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))) A₀ At (bookActualBandLayerHomeo P t)
    (book_actual_band_layer_homeo_equivariant P t) S.forward S.inverse


theorem book_actual_physical_reduced_diffeomorph_original_class (z : ↥(bookMomentLevelAction μ hInv c)) :
    (bookActualPhysicalReducedDiffeomorph t P A₀ At S) ((bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) z) = (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ((bookActualBandLayerHomeo P t) z) := rfl

theorem book_actual_physical_reduced_diffeomorph_inverse_class (z : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))) :
    ((bookActualPhysicalReducedDiffeomorph t P A₀ At S)).symm ((bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) z) = (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) ((bookActualBandLayerHomeo P t).symm z) := rfl

theorem book_actual_physical_reduced_same_homeomorph :
    ((bookActualPhysicalReducedDiffeomorph t P A₀ At S)).toHomeomorph = bookActualBandLayerOrbitHomeo P t := rfl

variable (Ω : BookNativeTwoForm E M) (ω₀ : BookNativeTwoForm H (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)))
  (ωt : BookNativeTwoForm H' (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))))
  (D : BookActualTargetLevelReductionTensor (F':=F') t Ω ωt)

include D in
/-- Compute the genuine transported reduced form upstairs using
the derivative of the commutative square of actual representatives. -/
theorem book_actual_physical_reduced_ambient_pullback :
    bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) (bookNativeTwoPullback (E:=H) (F:=H') (bookActualPhysicalReducedDiffeomorph t P A₀ At S) ωt) =
      bookNativeTwoPullback (E:=F) (F:=E) (fun z : ↥(bookMomentLevelAction μ hInv c) => (P.physical (z,t)).val) Ω := by
  have hSq : ((bookActualPhysicalReducedDiffeomorph t P A₀ At S) : (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ∘ (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) = (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ∘ (bookActualBandLayerHomeo P t) :=
    funext (book_actual_physical_reduced_diffeomorph_original_class t P A₀ At S)
  have hp := A₀.smoothClass.mdifferentiable (by simp)
  have hpt := At.smoothClass.mdifferentiable (by simp)
  have hd : MDifferentiable (M:=(BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) (M':=(BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) IH IHt (fun x : (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)) => ((bookActualPhysicalReducedDiffeomorph t P A₀ At S) x : (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))))) :=
    (bookActualPhysicalReducedDiffeomorph t P A₀ At S).mdifferentiable (by simp)
  have hT : MDifferentiable (M:=↥(bookMomentLevelAction μ hInv c)) (M':=↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι))))) IF IFt (fun z : ↥(bookMomentLevelAction μ hInv c) => ((bookActualBandLayerHomeo P t) z : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) := S.forward.mdifferentiable (by simp)
  calc
    _ = bookNativeTwoPullback (E:=F) (F:=H') (((bookActualPhysicalReducedDiffeomorph t P A₀ At S) : (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ∘ (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)))) ωt :=
      (book_native_two_pullback_comp (E:=F) (F:=H) (H:=H') (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) (bookActualPhysicalReducedDiffeomorph t P A₀ At S) hp hd ωt).symm
    _ = bookNativeTwoPullback (E:=F) (F:=H') ((bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ∘ (bookActualBandLayerHomeo P t)) ωt :=
      congrArg (fun f => bookNativeTwoPullback (E:=F) (F:=H') f ωt) hSq
    _ = bookNativeTwoPullback (E:=F) (F:=F') (bookActualBandLayerHomeo P t) (bookNativeTwoPullback (E:=F') (F:=H') (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) ωt) :=
      book_native_two_pullback_comp (E:=F) (F:=F') (H:=H') (bookActualBandLayerHomeo P t) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))))) hT hpt ωt
    _ = bookNativeTwoPullback (E:=F) (F:=F') (bookActualBandLayerHomeo P t) (bookNativeTwoPullback (E:=F') (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M) Ω) := by rw [D.pullbackEq]
    _ = bookNativeTwoPullback (E:=F) (F:=E) ((Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M) ∘ (bookActualBandLayerHomeo P t)) Ω :=
      (book_native_two_pullback_comp (E:=F) (F:=F') (H:=E) (bookActualBandLayerHomeo P t) (Subtype.val : ↥(bookMomentLevelAction μ hInv (c + (t:(BookActualClockCoordinates ι)))) → M) hT (D.inclusionSmooth.mdifferentiable (by simp)) Ω).symm
    _ = _ := rfl

variable {α : ι → ↥(bookMomentLevelAction μ hInv c) → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c)}
  (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv c) → M) Ω) α κ)

include D K in
/-- No descended curvature is needed for the actual upstairs
identity. In particular its linear combination is basic, being
the pullback of the difference of the two actual quotient fields. -/
theorem book_actual_physical_reduced_signed_pullback
  (hZero : bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) ω₀ = bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv c) → M) Ω) :
    bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) (bookNativeTwoPullback (E:=H) (F:=H') (bookActualPhysicalReducedDiffeomorph t P A₀ At S) ωt) =
      bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) ω₀ - ∑ j, (t:(BookActualClockCoordinates ι)) j • κ j := by
  rw [book_actual_physical_reduced_ambient_pullback t P A₀ At S Ω ωt D,
    book_actual_physical_fixed_clock_signed_tensor P K t,hZero]

include D K in
/-- If the actual individual curvature tensors are supplied on
the literal reference quotient, the exact all-rank signed equality
is on that quotient itself, with no auxiliary quotient or total-band
smooth structure. The equality is not among the inputs. -/
theorem book_actual_physical_reduced_signed_affine
  (hZero : bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) ω₀ = bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : ↥(bookMomentLevelAction μ hInv c) → M) Ω)
    (γ : ι → BookNativeTwoForm H (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c)))
    (hγ : ∀ j, bookNativeTwoPullback (E:=F) (F:=H) (bookBandOrbitClass G : ↥(bookMomentLevelAction μ hInv c) → (BookBandOrbitQuotient G ↥(bookMomentLevelAction μ hInv c))) (γ j) = κ j) :
    bookNativeTwoPullback (E:=H) (F:=H') (bookActualPhysicalReducedDiffeomorph t P A₀ At S) ωt = ω₀ - ∑ j, (t:(BookActualClockCoordinates ι)) j • γ j := by
  apply book_actual_fixed_orbit_two_pullback_injective A₀
  rw [book_actual_physical_reduced_signed_pullback t P A₀ At S Ω ω₀ ωt D K hZero,
    book_native_two_pullback_affine]
  simp only [hγ]

end Cannas.ActualBookNearbyFree
