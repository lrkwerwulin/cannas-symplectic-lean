import CannasHarness.Chapter30ActualReducedNativeChartPullback

/-! Smoothness of the exact quotient field is a local property,
proved using the genuine quotient section on its actual open
domain. The reconstructed tensor is not replaced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E F H X M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X] [ChartedSpace F X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,H)

/-- Exact equality over the whole original section domain. The
identity follows from the derivative of the true section equation
on an open set; no smoothness of the target field is assumed. -/
theorem book_actual_fixed_orbit_two_section_pullback
    (A : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=X))
    (i : X → M) (hi : ContMDiff IF IE ∞ i)
    (Ω : BookNativeTwoForm E M) (Γ : BookNativeTwoForm H Q)
    (hΓ : bookNativeTwoPullback (E:=F) (F:=H) p Γ = bookNativeTwoPullback (E:=F) (F:=E) i Ω)
    (U : Opens Q) (s : Q → X) (hs : ContMDiffOn IQ IF ∞ s U)
    (hps : ∀ q ∈ U, p (s q) = q) :
    EqOn Γ (bookNativeTwoPullback (E:=H) (F:=E) (i ∘ s) Ω) U := by
  intro a ha
  have hSD := (hs a ha).contMDiffAt (U.isOpen.mem_nhds ha)
  have hP : p ∘ s =ᶠ[𝓝 a] (id : Q → Q) := by
    filter_upwards [U.isOpen.mem_nhds ha] with z hz
    exact hps z hz
  have hI : bookNativeTwoPullback (E:=H) (F:=H) (id : Q → Q) Γ a = Γ a := by
    unfold bookNativeTwoPullback
    rw [mfderiv_id]
    ext u
    rfl
  calc
    Γ a = bookNativeTwoPullback (E:=H) (F:=H) (id : Q → Q) Γ a := hI.symm
    _ = bookNativeTwoPullback (E:=H) (F:=H) (p ∘ s) Γ a :=
      (book_actual_native_two_pullback_congr_germ _ _ Γ a hP).symm
    _ = bookNativeTwoPullback (E:=H) (F:=F) s (bookNativeTwoPullback (E:=F) (F:=H) p Γ) a :=
      book_actual_native_two_pullback_comp_at s p Γ a (hSD.mdifferentiableAt (by simp))
        (A.smoothClass.mdifferentiableAt (by simp))
    _ = bookNativeTwoPullback (E:=H) (F:=F) s (bookNativeTwoPullback (E:=F) (F:=E) i Ω) a := by rw [hΓ]
    _ = bookNativeTwoPullback (E:=H) (F:=E) (i ∘ s) Ω a :=
      (book_actual_native_two_pullback_comp_at s i Ω a (hSD.mdifferentiableAt (by simp))
        (hi.mdifferentiableAt (by simp))).symm

variable [IsManifold 𝓘(ℝ,H) ∞ (BookBandOrbitQuotient G X)]

/-- In the actual quotient chart around any point of its true
target, a real neighborhood is the chart preimage of the real
section domain. Its exact coefficient is the pullback of the
original ambient tensor by inclusion after the real section. -/
theorem book_actual_fixed_orbit_two_chart_original_section
    (A : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=X))
    (i : X → M) (hi : ContMDiff IF IE ∞ i)
    (Ω : BookNativeTwoForm E M) (Γ : BookNativeTwoForm H Q)
    (hΓ : bookNativeTwoPullback (E:=F) (F:=H) p Γ = bookNativeTwoPullback (E:=F) (F:=E) i Ω)
    (b : Q) (y : H) (hy : y ∈ (chartAt H b).target) :
    ∃ (U : Opens Q) (s : Q → X),
      (∀ q ∈ U, p (s q) = q) ∧ ContMDiffOn IQ IF ∞ s U ∧
      let c := chartAt H b
      let V := c.target ∩ ((c.symm : H → Q) ⁻¹' (U : Set Q))
      let K := (i ∘ s) ∘ (c.symm : H → Q)
      IsOpen V ∧ y ∈ V ∧ ContMDiffOn IQ IE ∞ K V ∧
        EqOn (bookActualNativeTwoInChart Γ b) (bookNativeTwoPullback (E:=H) (F:=E) K Ω) V := by
  classical
  let c := chartAt H b
  let a := c.symm y
  obtain ⟨U,ha,s,hs,hps⟩ := A.localSection a
  let S : Q → X := fun z => if hz : z ∈ U then s ⟨z,hz⟩ else s ⟨a,ha⟩
  have hOn : (fun z : U => S z.val) = s := funext fun z => dif_pos z.property
  have hSS (q : Q) (hq : q ∈ U) : ContMDiffAt IQ IF ∞ S q := by
    let z : U := ⟨q,hq⟩
    have hL : ContMDiffAt IQ IF ∞ (fun a : U => S a.val) z := by
      rw [hOn]
      exact hs z
    exact contMDiffAt_subtype_iff.mp hL
  have hS : ContMDiffOn IQ IF ∞ S U := fun q hq => (hSS q hq).contMDiffWithinAt
  have hPS (q : Q) (hq : q ∈ U) : p (S q) = q := by
    unfold S
    rw [dif_pos hq]
    exact hps ⟨q,hq⟩
  have hCoef := book_actual_fixed_orbit_two_section_pullback A i hi Ω Γ hΓ U S hS hPS
  let V := c.target ∩ ((c.symm : H → Q) ⁻¹' (U : Set Q))
  have hV : IsOpen V := c.symm.isOpen_inter_preimage U.isOpen
  have hC (z : H) (hz : z ∈ V) : ContMDiffAt IQ IQ ∞ (c.symm : H → Q) z :=
    (contMDiffOn_chart_symm (I:=IQ) (n:=∞) (x:=b)).contMDiffAt (c.open_target.mem_nhds hz.1)
  have hI (z : H) (hz : z ∈ V) : ContMDiffAt IQ IE ∞ (i ∘ S) (c.symm z) :=
    (hi (S (c.symm z))).comp (c.symm z) (hSS _ hz.2)
  refine ⟨U,S,hPS,hS,hV,⟨hy,ha⟩,?_,?_⟩
  · intro z hz
    exact ((hI z hz).comp z (hC z hz)).contMDiffWithinAt
  · intro z hz
    change (Γ (c.symm z)).compContinuousLinearMap (mfderiv IQ IQ (c.symm : H → Q) z) = _
    rw [hCoef hz.2]
    exact (book_actual_native_two_pullback_comp_at (c.symm : H → Q) (i ∘ S) Ω z
      ((hC z hz).mdifferentiableAt (by simp)) ((hI z hz).mdifferentiableAt (by simp))).symm

/-- The complete alternating coefficient of the identical actual
quotient tensor is smooth in every native quotient chart. -/
theorem book_actual_fixed_orbit_two_smooth_from_original
    [IsManifold IE ∞ M]
    (A : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=X))
    (i : X → M) (hi : ContMDiff IF IE ∞ i)
    (Ω : BookNativeTwoForm E M) (hΩ : BookNativeTwoSmoothInCharts Ω) (Γ : BookNativeTwoForm H Q)
    (hΓ : bookNativeTwoPullback (E:=F) (F:=H) p Γ = bookNativeTwoPullback (E:=F) (F:=E) i Ω) :
    BookNativeTwoSmoothInCharts Γ := by
  intro b y hy
  let c := chartAt H b
  obtain ⟨U,s,_,_,hV,hyV,hK,hEq⟩ := book_actual_fixed_orbit_two_chart_original_section A i hi Ω Γ hΓ b y hy
  let K : H → M := (i ∘ s) ∘ (c.symm : H → Q)
  have h := book_actual_native_two_model_pullback_smooth_at Ω hΩ K _ hV hK y hyV
  exact (h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hyV) hEq)).contDiffWithinAt

end Cannas.ActualBookNearbyFree
