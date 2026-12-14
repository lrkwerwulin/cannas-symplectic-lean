import CannasHarness.Chapter11HoferNativeBishopPositiveHorizontalPatchSeamGap

/-! Independent literal audit of the same original curves, actual
Euclidean neighborhoods and native derivatives on the true fixed
subsequence, with the same original product Lebesgue measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 31500000
set_option synthInstance.maxHeartbeats 1950000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferCayleyPositiveHorizontalDepthMassRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
local notation "IP" => 𝓘(ℝ,P)
local notation "cx" => Complex.equivRealProdCLM.symm

theorem actual_same_round_map_original_distance_and_depth_raw
    {r ρ δ R₀ cap : ℝ} (hr : 0<r) (hρ : 0<ρ) (hδ : 0<δ)
    (hsmall : ρ*R₀≤2*r) (q : ℂ) (hq : ‖q‖=1) (z₀ y : P)
    (hSeam : z₀.1=0) (hy : δ≤-y.1) (hR : ‖cx y‖≤R₀) (hNear : ‖cx (y-z₀)‖≤cap) :
    let T := nativeCayleyDiskChart r ρ q
    let c := ρ/(2*r)
    ‖cx (T y-T z₀)‖=ρ*‖cx (y-z₀)‖/
      (‖1-(c:ℂ)*cx y‖*‖1-(c:ℂ)*cx z₀‖) ∧
    ‖cx (T y-T z₀)‖≤cap*ρ ∧
    r-‖cx (T y)‖≥(δ/4)*ρ := by
  have hL : y.1≤0 := by linarith only [hδ,hy]
  have he := native_hofer_Cayley_original_distance_exact hr hρ q hq hL hSeam.le
  have hle : ‖cx (nativeCayleyDiskChart r ρ q y-nativeCayleyDiskChart r ρ q z₀)‖≤cap*ρ :=
    (native_hofer_Cayley_original_distance_le_rescaled hr hρ q hq hL hSeam.le).trans
      ((mul_le_mul_of_nonneg_left hNear hρ.le).trans_eq (mul_comm _ _))
  exact ⟨he,hle,native_hofer_Cayley_original_depth_ge_one_quarter_scale hr hρ hδ hsmall q hq y hy hR⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_Bishop_horizontal_image_area_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (m : ℕ)
    {S : Set P} (hS : MeasurableSet S) (hL : S⊆{z : P|z.1<0}) :
    let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
    let u := F.projection m∘T
    let a := fun z=>F.height m (T z)-(F.boundaryHeight m-height)
    let f y := let x := F.projection m y
               let v := reebProjection α X x (mfderiv IP IE (F.projection m) y (1,0))
               Form.eval₂ (Form.exteriorDerivative α) x v (J x v)
    MeasurableSet (T '' S) ∧ IntegrableOn f (T '' S) (volume.prod volume) ∧
      (∫⁻ z in S,ENNReal.ofReal (actualHoferDensity α u a (fun _=>1) z) ∂(volume.prod volume))=
        ENNReal.ofReal (∫ y in T '' S,f y ∂(volume.prod volume)) := by
  exact actual_native_bishop_Cayley_horizontal_area_exact_image F hr hα hX hJ b ρ hρ height m hS hL

theorem actual_same_original_fixed_window_positive_horizontal_supplies_seam_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0)) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source) (hBack : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (z₀ : P) (hSeam : z₀.1=0) (γ : ℝ) (K' : Set W) (N : NNReal) (hK' : K'⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→(P→L[ℝ]W))
    (hC : let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ K' N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
      (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)∈Q.target)
    (x : P) (hx : x∈ball z₀ γ∩nativeHoferCROpenLeft)
    (hPos : let u := fun y=>(Q (g y)).2
      0<Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x (1,0) (0,1)) :
    ∃ (S : Set P) (δ R₀ cap ε η : ℝ),MeasurableSet S ∧ S⊆ball z₀ γ∩nativeHoferCROpenLeft ∧
      0<δ ∧ 0<R₀ ∧ 0<cap ∧ 0<ε ∧ 0<η ∧
        (∀ y∈S,δ≤ -y.1 ∧ ‖cx y‖≤R₀ ∧ ‖cx (y-z₀)‖≤cap) ∧
      ∀ᶠ n in atTop,
        let m := σ n
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        let p := T z₀
        let B := {y∈nativeHoferRoundDisk r|‖cx (y-p)‖≤cap*ρ m ∧ (δ/4)*ρ m≤r-‖cx y‖}
        let f y := let u := F.projection m y
                   let v := reebProjection α X u (mfderiv IP IE (F.projection m) y (1,0))
                   Form.eval₂ (Form.exteriorDerivative α) u v (J u v)
        let β := ((δ/4)*ε)/(2*Real.pi*cap^2)
        ε≤(∫ y in B,f y ∂(volume.prod volume)) ∧
        β/(ρ m)≤fderiv ℝ (F.height m) p (r⁻¹ • p) ∧
        η≤fderiv ℝ (fun z=>F.height m (T z)-(F.boundaryHeight m-height)) z₀ (1,0) := by
  obtain ⟨S,δ,R₀,cap,ε,hS,hSU,_,hδ,hR₀,hCap,hε,hGeom,hη,hFinal⟩ :=
    actual_native_bishop_same_Cayley_C1_positive_horizontal_patch_forces_original_mass_and_seam_gap
      F hr hα hX hJ b ρ hρ hρ₀ height Q hQ hBack z₀ hSeam γ K' N hK' σ g D hC hImg x hx hPos
  refine ⟨S,δ,R₀,cap,ε,((δ/4)*ε)/(2*Real.pi*cap^2)/(1+(1:ℝ)^2),hS,hSU,hδ,hR₀,hCap,hε,hη,hGeom,?_⟩
  exact hFinal.mono (fun _ h=>⟨h.1,h.2.1,h.2.2.2⟩)

#print axioms actual_same_round_map_original_distance_and_depth_raw
#print axioms actual_original_Bishop_horizontal_image_area_raw
#print axioms actual_same_original_fixed_window_positive_horizontal_supplies_seam_raw
end ActualHoferCayleyPositiveHorizontalDepthMassRaw
