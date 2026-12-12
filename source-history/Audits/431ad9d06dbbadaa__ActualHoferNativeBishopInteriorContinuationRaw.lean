import CannasHarness.Chapter11HoferNativeBishopInteriorContinuation

/-! Literal original geometric inputs and explicit conditional native
first-jet convergence on the actual selected affine disks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Filter Function Manifold Bundle Metric MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => ℝ×ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem actual_hofer_characteristic_bishop_interior_chain_raw
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (r : ℝ) (hr : 0<r) (ι : P→M) (K V : Set P) (hV : IsOpen V)
    (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V)
    (u : ℕ→P→M) (a : ℕ→P→ℝ) (v : ℕ→P→P) (c : ℕ→ℝ)
    (W : ℕ→Set P) (hW : ∀ n,IsOpen (W n))
    (hCover : ∀ n,{z : P|z.1^2+z.2^2≤r^2}⊆W n)
    (hu : ∀ n,ContMDiffOn IP IE ∞ (u n) (W n))
    (ha : ∀ n,ContDiffOn ℝ ∞ (a n) (W n))
    (hv : ∀ n,ContDiffOn ℝ ∞ (v n) (W n))
    (hCR : ∀ n (z : P),z.1^2+z.2^2<r^2→CylindricalCRAt α R (J (u n z)) (u n) (a n) z)
    (hA : ∀ n (z : P),z.1^2+z.2^2=r^2→a n z=c n)
    (hInj : ∀ n,InjOn (v n) {z : P|z.1^2+z.2^2<r^2})
    (hImage : ∀ n,MapsTo (v n) {z : P|z.1^2+z.2^2≤r^2} K)
    (hB : ∀ n (z : P),z.1^2+z.2^2=r^2→u n z=ι (v n z))
    (σ : TB→ℝ) (hσ : Continuous σ) (hσ₀ : ∀ w,0≤σ w)
    (hσScale : ∀ (p : M) (ρ : ℝ) (w : E),0≤ρ→σ (⟨p,ρ • w⟩ : TB)=ρ*σ (⟨p,w⟩ : TB))
    (q : ℕ→P) (hq : ∀ n,(q n).1^2+(q n).2^2<r^2) :
    let D : Set P := {z|z.1^2+z.2^2<r^2}
    let C : Set P := {z|z.1^2+z.2^2=r^2}
    let G := fun (f : P→M) (h : P→ℝ) (z : P)=>
      max (‖fderiv ℝ h z ((1,0):P)‖+σ ⟨f z,mfderiv IP IE f z ((1,0):P)⟩)
          (‖fderiv ℝ h z ((0,1):P)‖+σ ⟨f z,mfderiv IP IE f z ((0,1):P)⟩)
    let cap := ENNReal.ofReal (∫ x in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) x| ∂volume)
    Tendsto (fun n=>infDist (q n) C*G (u n) (a n) (q n)) atTop atTop →
    ∃ N : ℕ,∃ b : ℕ→P,∃ ρ : ℕ→ℝ,
      let T := fun n (z : P)=>b n+ρ n • z
      let D' := fun n=>T n ⁻¹' D
      let U := fun n=>u (n+N)∘T n
      let A := fun n z=>a (n+N) (T n z)-a (n+N) (b n)
      Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun n=>infDist (0:P) (frontier (D' n))) atTop atTop ∧
      (∀ n,b n∈D ∧ 0<ρ n ∧ G (U n) (A n) (0:P)=1 ∧
        (∀ z∈D' n,CylindricalCRAt α R (J (U n z)) (U n) (A n) z) ∧
        (∀ z∈frontier (D' n),A n z=c (n+N)-a (n+N) (b n)) ∧
        actualOpenDomainHoferEnergy α (U n) (A n) (D' n)=
          ENNReal.ofReal (nativeDiskSignedBoundaryAction α (u (n+N)) r) ∧
        actualOpenDomainHoferEnergy α (U n) (A n) (D' n)≤cap) ∧
      (∀ L : ℝ,∀ᶠ n : ℕ in atTop,∀ z∈closedBall (0:P) L,z∈D' n ∧ G (U n) (A n) z≤2) ∧
      (∀ (τ : ℕ→ℕ),StrictMono τ→∀ (f : P→M) (h : P→ℝ),ContMDiff IP IE ∞ f→ContDiff ℝ ∞ h→
        (∀ z,Tendsto (fun n=>A (τ n) z) atTop (𝓝 (h z)))→
        (∀ z w,Tendsto (fun n=>fderiv ℝ (A (τ n)) z w) atTop (𝓝 (fderiv ℝ h z w)))→
        (∀ z w,Tendsto (fun n=>(⟨U (τ n) z,mfderiv IP IE (U (τ n)) z w⟩ : TB))
          atTop (𝓝 (⟨f z,mfderiv IP IE f z w⟩ : TB)))→
        h (0:P)=0 ∧ G f h (0:P)=1 ∧
        (∀ z,CylindricalCRAt α R (J (f z)) f h z) ∧
        (∃ x y : P,(h x,f x)≠(h y,f y)) ∧
        actualOpenDomainHoferEnergy α f h (univ:Set P)≤cap ∧
        actualOpenDomainHoferEnergy α f h (univ:Set P)<(∞:ℝ≥0∞)) := by
  intro D C G cap hWeighted
  let F : NativeFixedCharacteristicBishopFamily α R J r ι K :=
    ⟨u,a,v,c,W,hW,hCover,hu,ha,hv,hCR,hA,hInj,hImage,hB⟩
  obtain ⟨S,hFront,hSigned,hLimit⟩ :=
    actual_native_given_characteristic_bishop_interior_chain F hr σ hσ hσ₀ hσScale
      hα hR hJ hJC hV hι hK hKV q hq hWeighted
  refine ⟨S.tailOffset,S.center,S.scale,S.scale_zero,hFront,?_,S.controlled,?_⟩
  · intro n
    obtain ⟨_,_,_,hCR',hA',hEq,hLe⟩ := hSigned n
    exact ⟨S.center_inside n,S.scale_pos n,S.origin_normalized n,hCR',hA',hEq,hLe⟩
  · intro τ hτ f h hf hh h0 hD hM
    obtain ⟨F',hF,hH,hZero,hG,hNon,hEnergy,hFinite⟩ := hLimit τ hτ f h hf hh ⟨h0,hD,hM⟩
    have hCR' := F'.equations
    simp only [hF,hH] at hZero hG hNon hEnergy hFinite hCR'
    exact ⟨hZero,hG,hCR',hNon,hEnergy,hFinite⟩

theorem actual_hofer_scaled_near_boundary_not_exhaustion_raw
    (r : ℝ) (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (L : ℝ)
    (hL : ∃ᶠ n : ℕ in atTop,infDist (b n) {z : P|z.1^2+z.2^2=r^2}/ρ n≤L) :
    ¬(∀ A : ℝ,∀ᶠ n : ℕ in atTop,closedBall (0:P) A⊆
      (fun z : P=>b n+ρ n • z) ⁻¹' {z : P|z.1^2+z.2^2<r^2}) :=
  native_bubble_no_whole_plane_exhaustion_of_frequently_near_boundary hr b ρ hρ L hL

#print axioms actual_hofer_characteristic_bishop_interior_chain_raw
#print axioms actual_hofer_scaled_near_boundary_not_exhaustion_raw
