import CannasHarness.Chapter11HoferNativeAffineBubbleCutoffTransport
import CannasHarness.Chapter11HoferNativeBubbleFirstJets

/-! A first-derivative size on genuine Cartesian symplectization
maps, measured by the two actual differentiated columns. This is
an intrinsic target measurement with respect to the supplied
continuous fiber speed, not the norm of a coordinate representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeBubbleColumnSize (speed : TB→ℝ) (u : P→M) (a : P→ℝ) (z v : P) : ℝ :=
  ‖fderiv ℝ a z v‖+speed (nativeBubbleDirection u z v)

def nativeBubbleGradientSize (speed : TB→ℝ) (u : P→M) (a : P→ℝ) (z : P) : ℝ :=
  max (nativeBubbleColumnSize speed u a z domainS) (nativeBubbleColumnSize speed u a z domainT)

theorem native_bubble_actual_direction_continuousOn {W : Set P} (hW : IsOpen W)
    (u : P→M) (hu : ContMDiffOn IP IE ∞ u W) (v : P) :
    ContinuousOn (fun z=>nativeBubbleDirection (E:=E) u z v) W := by
  let sec : P→TangentBundle IP P := fun z=>⟨z,v⟩
  let prod : P→ModelProd P P := fun z=>(z,v)
  have hc : sec=(tangentBundleModelSpaceHomeomorph IP).symm∘prod := by
    funext z
    rfl
  have hs : Continuous sec := by
    rw [hc]
    exact (tangentBundleModelSpaceHomeomorph IP).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hM := hu.continuousOn_tangentMapWithin (by simp) hW.uniqueMDiffOn
  exact (hM.comp hs.continuousOn (fun _ hx=>hx)).congr (fun z hz=>by
    change (⟨u z,mfderiv IP IE u z v⟩ : TB)=⟨u z,mfderivWithin IP IE u W z v⟩
    rw [mfderivWithin_of_isOpen hW hz])

theorem native_bubble_column_size_continuousOn {W : Set P} (hW : IsOpen W)
    (speed : TB→ℝ) (hs : Continuous speed) (u : P→M) (a : P→ℝ)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) (v : P) :
    ContinuousOn (fun z=>nativeBubbleColumnSize speed u a z v) W :=
  ((ha.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const).norm.add
    (hs.comp_continuousOn (native_bubble_actual_direction_continuousOn hW u hu v))

theorem native_bubble_gradient_size_continuousOn {W : Set P} (hW : IsOpen W)
    (speed : TB→ℝ) (hs : Continuous speed) (u : P→M) (a : P→ℝ)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) :
    ContinuousOn (nativeBubbleGradientSize speed u a) W :=
  continuous_max.comp_continuousOn
    ((native_bubble_column_size_continuousOn hW speed hs u a hu ha domainS).prodMk
      (native_bubble_column_size_continuousOn hW speed hs u a hu ha domainT))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bubble_gradient_size_nonneg (speed : TB→ℝ) (hs : ∀ w,0≤speed w)
    (u : P→M) (a : P→ℝ) (z : P) : 0≤nativeBubbleGradientSize speed u a z :=
  (add_nonneg (norm_nonneg _) (hs _)).trans
    (le_max_left (nativeBubbleColumnSize speed u a z domainS) _)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bubble_actual_column_size_scales
    (speed : TB→ℝ)
    (hSpeed : ∀ (p : M) (c : ℝ) (w : E),0≤c→
      speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    (b : P) {ρ : ℝ} (hρ : 0<ρ) (shift : ℝ) (z : P)
    (hz : nativeBubbleAffine b ρ z∈W) (v : P) :
    nativeBubbleColumnSize speed (nativeBubbleProjection u b ρ)
      (nativeBubbleHeight a b ρ shift) z v=
        ρ*nativeBubbleColumnSize speed u a (nativeBubbleAffine b ρ z) v := by
  obtain ⟨hU,hA⟩ := native_bubble_actual_columns u a hW hu ha b ρ shift z hz v
  have hS : speed (nativeBubbleDirection (nativeBubbleProjection u b ρ) z v)=
      ρ*speed (nativeBubbleDirection u (nativeBubbleAffine b ρ z) v) := by
    change speed (⟨u (nativeBubbleAffine b ρ z),
      mfderiv IP IE (nativeBubbleProjection u b ρ) z v⟩ : TB)=
        ρ*speed (⟨u (nativeBubbleAffine b ρ z),mfderiv IP IE u (nativeBubbleAffine b ρ z) v⟩ : TB)
    rw [hU,hSpeed _ _ _ hρ.le]
  unfold nativeBubbleColumnSize
  rw [hS,hA,norm_mul,Real.norm_eq_abs,abs_of_pos hρ,mul_add]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bubble_actual_gradient_size_scales
    (speed : TB→ℝ)
    (hSpeed : ∀ (p : M) (c : ℝ) (w : E),0≤c→
      speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    (b : P) {ρ : ℝ} (hρ : 0<ρ) (shift : ℝ) (z : P)
    (hz : nativeBubbleAffine b ρ z∈W) :
    nativeBubbleGradientSize speed (nativeBubbleProjection u b ρ)
      (nativeBubbleHeight a b ρ shift) z=
        ρ*nativeBubbleGradientSize speed u a (nativeBubbleAffine b ρ z) := by
  let x := nativeBubbleColumnSize speed u a (nativeBubbleAffine b ρ z) domainS
  let y := nativeBubbleColumnSize speed u a (nativeBubbleAffine b ρ z) domainT
  unfold nativeBubbleGradientSize
  rw [native_bubble_actual_column_size_scales speed hSpeed u a hW hu ha b hρ shift z hz domainS,
    native_bubble_actual_column_size_scales speed hSpeed u a hW hu ha b hρ shift z hz domainT]
  change max (ρ*x) (ρ*y)=ρ*max x y
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hρ.le)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hρ.le)]

#print axioms native_bubble_actual_direction_continuousOn
#print axioms native_bubble_gradient_size_continuousOn
#print axioms native_bubble_actual_column_size_scales
#print axioms native_bubble_actual_gradient_size_scales
end CannasHarness.Smooth.Ch11HoferNativeBubble
