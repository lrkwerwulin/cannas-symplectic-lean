import CannasHarness.Chapter30ActualBandNativeOrbitVertical

/-! Differentiate the literal original descended moment
relation. The exact native smoothness of the two maps is
kept explicit, not a supposition about their derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
local notation "Y" => (BookActualClockCoordinates ι)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=c) (r:=r))
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
/-- The restriction of the original moment along its
actual open subtype has the same jet as the ambient moment. -/
theorem book_actual_band_moment_restriction_derivative
    (hμ : ContMDiff IE IY ∞ μ) {S : Opens M} (u : S) :
    HasMFDerivAt IE IY (fun z : S => μ z.val) u (mfderiv IE IY μ u.val) := by
  have h := (hμ.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    (book_hasMFDerivAt_native_open_subtype_val (E:=E) S u)
  exact h.congr_mfderiv (ContinuousLinearMap.comp_id _)

variable [ChartedSpace (H × BookActualClockCoordinates ι)
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]

/-- On the actual physical source and the same native
quotient, the true descended moment differential factors
the original ambient moment jet through the original p_U.
This is the chain rule for the literal original equality,
not an assumed differential factorization. -/
theorem book_actual_band_projection_jet_moment_factor
    (hμ : ContMDiff IE IY ∞ μ)
    (hp : ContMDiff IE IQ ∞
      (fun u : bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous => p_U u))
    (hν : ContMDiff IQ IY ∞ ν)
    (u : bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) :
    (mfderiv IQ IY ν (p_U u) : H×Y →L[ℝ] Y).comp
      (mfderiv IE IQ (fun w : bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous => p_U w) u) =
        mfderiv IE IY μ u.val := by
  let U := bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous
  let p : U → Q_U := fun b => p_U b
  have hEq : ν ∘ p = (fun b : U => μ b.val) :=
    funext (fun b => book_physical_band_orbit_moment_rep (b:U₀))
  have hd := mfderiv_comp (I:=IE) (I':=IQ) (I'':=IY) (f:=p) (g:=ν) u
    (hν.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [hEq] at hd
  exact hd.symm.trans (book_actual_band_moment_restriction_derivative hμ u).mfderiv

end Cannas.ActualBookNearbyFree
