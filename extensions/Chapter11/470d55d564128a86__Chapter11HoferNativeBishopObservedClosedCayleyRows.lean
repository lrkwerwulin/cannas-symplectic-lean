import CannasHarness.Chapter11HoferNativeBishopFarAffineObservedBound

/-! Genuine observed Cayley rows on the entire closed left half-plane.
The old full closed-disk normalization controls their derivatives
also at the seam, before any choice of a native target boundary chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 700000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeBishopClosedCayleyLeft : Set P := {z : P|z.1≤0}

theorem native_bishop_closed_cayley_left_convex : Convex ℝ nativeBishopClosedCayleyLeft := by
  intro x hx y hy a b ha hb _
  change x.1≤0 at hx
  change y.1≤0 at hy
  change a*x.1+b*y.1≤0
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

def nativeBishopSelectedDiskChart (b : ℕ→P) (ρ : ℕ→ℝ) (r : ℝ) (n : ℕ) : P→P :=
  nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))

def nativeBishopSelectedCayleyObserved
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (a₀ : ℝ) (b : ℕ→P) (ρ : ℕ→ℝ) (k n : ℕ) (z : P) : ℝ×V :=
  let y := nativeBishopSelectedDiskChart b ρ r n z
  (F.height k y-(F.boundaryHeight k-a₀),j (F.projection k y))

theorem actual_native_bishop_selected_cayley_observation_closes_left_row
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff IE IV ∞ j) (a₀ : ℝ)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (n : ℕ) :
    let f := nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (n+S.tail) n
    LipschitzOnWith (8:NNReal) f nativeBishopClosedCayleyLeft ∧
      (∀ z∈nativeBishopClosedCayleyLeft,DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖≤8) ∧
      (∀ z : P,z.1=0→(f z).1=a₀ ∧ (f z).2∈(j∘ι) '' K) := by
  let ρ := S.scale n
  let b := S.center n
  let k := n+S.tail
  let T := nativeBishopSelectedDiskChart S.center S.scale r n
  let u := F.projection k
  let a := fun y=>F.height k y-(F.boundaryHeight k-a₀)
  let w := fun y=>(a y,j (u y))
  let f := nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale k n
  have hTd (z : P) (hz : z∈nativeBishopClosedCayleyLeft) :
      T z∈nativeHoferRoundClosedDisk r :=
    actual_native_bishop_Cayley_closed_left_maps_true_disk hr ρ (S.scale_pos n) b hz
  have hDer (z : P) (hz : z∈nativeBishopClosedCayleyLeft) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖≤8 := by
    let y := T z
    have hy := (F.roundClosed_subset k) (hTd z hz)
    have hu := ((F.projection_smooth k y hy).contMDiffAt
      ((F.isOpen_neighborhood k).mem_nhds hy)).mdifferentiableAt (by simp)
    have hb := ((F.height_smooth k y hy).contDiffAt
      ((F.isOpen_neighborhood k).mem_nhds hy)).differentiableAt (by simp)
    have ha : HasFDerivAt a (fderiv ℝ (F.height k) y) y := hb.hasFDerivAt.sub_const _
    have hJ := hj.mdifferentiableAt (x:=u y) (by simp)
    have hw : HasFDerivAt w
        ((fderiv ℝ (F.height k) y).prod ((mfderiv IE IV j (u y)).comp (mfderiv IP IE u y))) y := by
      exact ((native_bishop_affine_observed_hasFDerivAt j u a y hJ hu ha.differentiableAt).congr_fderiv
        (by rw [ha.fderiv]))
    have hOriginal := (native_bishop_observed_opNorm_cap_and_normalized_lower j u (F.height k) y hJ hu hb).1
    rw [(native_bishop_affine_observed_hasFDerivAt j u (F.height k) y hJ hu hb).fderiv] at hOriginal
    rw [← hw.fderiv] at hOriginal
    have hCap := S.full_closed_disk_cap n y (hTd z hz)
    change ρ*nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u (F.height k) y≤2 at hCap
    have hW : ρ*‖fderiv ℝ w y‖≤4 := by
      calc
        ρ*‖fderiv ℝ w y‖≤ρ*(2*nativeBubbleGradientSize
            (nativeBishopAffineObservedSpeed (E:=E) j) u (F.height k) y) :=
          mul_le_mul_of_nonneg_left hOriginal (S.scale_pos n).le
        _=2*(ρ*nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u (F.height k) y) := by ring
        _≤4 := by linarith
    have hT : DifferentiableAt ℝ T z :=
      (native_cayley_left_hasFDerivAt hr (S.scale_pos n) _ z hz).differentiableAt
    have hCom := hw.differentiableAt.hasFDerivAt.comp z hT.hasFDerivAt
    change HasFDerivAt f ((fderiv ℝ w y).comp (fderiv ℝ T z)) z at hCom
    refine ⟨hCom.differentiableAt,?_⟩
    rw [hCom.fderiv]
    calc
      ‖(fderiv ℝ w y).comp (fderiv ℝ T z)‖≤‖fderiv ℝ w y‖*‖fderiv ℝ T z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖fderiv ℝ w y‖*(2*ρ) := mul_le_mul_of_nonneg_left
        (actual_native_hofer_Cayley_world_derivative_norm_le_scale hr (S.scale_pos n) _
          (native_cayley_radial_dir_unit b) z hz) (norm_nonneg _)
      _=2*(ρ*‖fderiv ℝ w y‖) := by ring
      _≤8 := by linarith
  refine ⟨?_,hDer,?_⟩
  · apply native_bishop_closed_cayley_left_convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    · exact fun z hz=>(hDer z hz).1
    · intro z hz
      exact_mod_cast (hDer z hz).2
  · intro z hz
    have hC := ((native_cayley_cartesian_bijective_boundary hr (S.scale_pos n) _
      (native_cayley_radial_dir_unit b)).mapsTo hz).1
    have hy : T z∈nativeRoundBoundary r := hC
    refine ⟨?_,?_⟩
    · change F.height k (T z)-(F.boundaryHeight k-a₀)=a₀
      rw [F.disk_constant_height k _ hy]
      ring
    · refine ⟨F.filling k (T z),F.filling_image k (hTd z (show z.1≤0 from hz.le)),?_⟩
      change j (ι (F.filling k (T z)))=j (F.projection k (T z))
      rw [F.boundary_filling k _ hy]

#print axioms native_bishop_closed_cayley_left_convex
#print axioms actual_native_bishop_selected_cayley_observation_closes_left_row
end CannasHarness.Smooth.Ch11HoferNativeBubble

