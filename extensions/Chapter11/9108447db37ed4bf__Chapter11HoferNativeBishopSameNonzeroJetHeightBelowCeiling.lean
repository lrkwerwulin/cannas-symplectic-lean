import CannasHarness.Chapter11HoferNativeBishopSameOriginalStrictLeftActualEnergy
import CannasHarness.Chapter11HoferNativeNonzeroInteriorJetHeightOrHorizontal

/-! Under the actual signed cylindrical equation, a genuine nonzero
interior jet cannot occur at a point attaining the height ceiling.
The horizontal-positive alternative is excluded there by the
actual smooth Laplacian identity and the local maximum test. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold IE ∞ M] in
theorem native_bishop_strict_actual_contact_positivity_nonnegative
    (α : Form E M 1) (J : M→E→L[ℝ]E)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w)) :
    ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w) := by
  intro p w hw
  by_cases he : w=0
  · rw [he,map_zero]
    let β : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
    change 0≤β ![0,0]
    exact (β.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)).ge
  · exact (hStrict p w hw he).le

theorem native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
    (α : Form E M 1) (hα : α.IsSmooth) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈U,CylindricalCRAt α X (J (u z)) u a z)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (A : ℝ) (x : P) (hx : x∈U) (hTop : ∀ z∈U,a z≤A)
    (hJet : ¬(fderiv ℝ a x=0 ∧ mfderiv IP IE u x=0)) :
    0<A-a x := by
  let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x domainS domainT
  have hE : ∀ᶠ z in 𝓝 x,a z≤A := mem_of_superset (hU.mem_nhds hx) (fun z hz=>hTop z hz)
  rcases native_hofer_true_CR_nonzero_interior_jet_positive_horizontal_or_height_deficit
    α X hX (J (u x)) u a A x (hCR x hx) (hStrict (u x)) hE hJet with hPos | ⟨_,_,hGap⟩
  · have hLiteral : H=Form.eval₂ (Form.exteriorDerivative α) (u x)
        (mfderiv IP IE u x domainS) (mfderiv IP IE u x domainT) := by
      unfold H Form.eval₂ Form.pullback
      change Form.exteriorDerivative α (u x) (fun i=>mfderiv IP IE u x (![domainS,domainT] i))=
        Form.exteriorDerivative α (u x) ![mfderiv IP IE u x domainS,mfderiv IP IE u x domainT]
      congr 1
      funext i
      fin_cases i <;> rfl
    have hH : H=nativeHalfHorizontalDensity α X (fun p w=>J p w) u x := by
      rw [hLiteral,exterior_eq_on_reeb_projected_pair α X hX (u x),(hCR x hx).horizontal_t]
      rfl
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hTop x hx)
    intro hEq
    have hm : IsLocalMax a x := by
      rw [IsLocalMax]
      exact hE.mono (fun _ hz=>hEq.symm ▸ hz)
    have hd := native_hofer_local_actual_laplacian_nonpos_at_max a hU ha x hx hm
    rw [native_hofer_true_open_cylindrical_CR_height_laplacian α hα X hX J u a hU hu ha hCR x hx,
      ←hH] at hd
    exact (not_lt.mpr hd) hPos
  · exact hGap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_original_height_le_fixed_seam
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (z : P) (hz : z∈nativeBishopClosedCayleyLeft) : (L.g z).1≤A := by
  let k := fun n=>σ (L.τ n)
  let f := fun n=>nativeBishopSelectedCayleyObserved F j A S.center S.scale (k n+S.tail) (k n)
  have hP : Tendsto (fun n=>(f n z).1) atTop (𝓝 (L.g z).1) :=
    continuous_fst.continuousAt.tendsto.comp
      ((L.value_tend ‖z‖).tendsto_at ⟨mem_closedBall_zero_iff.mpr le_rfl,hz⟩)
  refine le_of_tendsto' hP (fun n=>?_ )
  let T := nativeBishopSelectedDiskChart S.center S.scale r (k n)
  have hT : T z∈nativeHoferRoundClosedDisk r :=
    actual_native_bishop_Cayley_closed_left_maps_true_disk hr (S.scale (k n))
      (S.scale_pos (k n)) (S.center (k n)) hz
  have hD := actual_native_bishop_original_round_height_le_boundary F hr hα hX
    (native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict) (k n+S.tail) (T z) hT
  change F.height (k n+S.tail) (T z)-(F.boundaryHeight (k n+S.tail)-A)≤A
  linarith

end NativeBishopActualBoundedDepthCayleyC0

#print axioms native_bishop_strict_actual_contact_positivity_nonnegative
#print axioms native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_original_height_le_fixed_seam
end CannasHarness.Smooth.Ch11HoferNativeBubble

