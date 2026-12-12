import CannasHarness.Chapter11HoferNativeCayleyBoundarySubsequence
import CannasHarness.Chapter11HoferNativeCayleyBoundaryTransfer

/-! Actual original round disk and frontier, exact rational Cayley
maps and true first derivatives, with a separate characteristic trace
and a separate native interior CR test. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Filter Function Manifold Complex
open scoped Topology ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => (ℝ×ℝ)
local notation "CE" => Complex.equivRealProdCLM
local notation "IP" => 𝓘(ℝ,P)

theorem actual_hofer_cayley_near_boundary_coordinates_raw
    (r : ℝ) (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ₀ : ∀ n,0<ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,(b n).1^2+(b n).2^2<r^2)
    (L : ℝ) :
    let C : Set P := {z|z.1^2+z.2^2=r^2}
    (∃ᶠ n : ℕ in atTop,Metric.infDist (b n) C/ρ n≤L) →
    ∃ τ : ℕ→ℕ,∃ p : P,∃ d : ℝ,
      let q := fun n=>nativeCayleyRadialDir (b (τ n))
      let h := fun n=>(r-‖Complex.equivRealProdCLM.symm (b (τ n))‖)/ρ (τ n)
      let c := fun n=>ρ (τ n)/(2*r)
      let V := fun n (z : P)=>1-(c n:ℂ)*Complex.equivRealProdCLM.symm z
      let T := fun n (z : P)=>CE ((q n*(r:ℂ))*
        ((1+(c n:ℂ)*Complex.equivRealProdCLM.symm z)/V n z))
      let S := fun n (z : P)=>CE (q n*((h n:ℂ)+Complex.equivRealProdCLM.symm z/V n z))
      let q₀ := Complex.equivRealProdCLM.symm p/(r:ℂ)
      let F := fun z : P=>CE (q₀*(((d/r:ℝ):ℂ)+Complex.equivRealProdCLM.symm z))
      let U := fun n=>(fun z : P=>b (τ n)+ρ (τ n) • z) ⁻¹' {z : P|z.1^2+z.2^2<r^2}
      let D := fun n (z : P)=>nativeCayleyProdMultiplier (q n/(V n z)^2)
      StrictMono τ ∧ p∈C ∧ d∈Icc (0:ℝ) (2*r*L) ∧
      (∀ n,BijOn (S n) {z|z.1<0} (U n) ∧
        BijOn (S n) {z|z.1=0}
          {z|z∈frontier (U n) ∧ b (τ n)+ρ (τ n) • z≠CE (-(q n*(r:ℂ)))} ∧
        (∀ z : P,z.1≤0→T n z=b (τ n)+ρ (τ n) • S n z ∧ HasFDerivAt (S n) (D n z) z)) ∧
      (∀ W : Set P,IsCompact W→(∀ z∈W,z.1≤0)→
        TendstoUniformlyOn (fun n z=>(S n z,D n z)) (fun z=>(F z,nativeCayleyProdMultiplier q₀)) atTop W) ∧
      (∀ z,p.1*(F z).1+p.2*(F z).2=d+r*z.1 ∧ HasFDerivAt F (nativeCayleyProdMultiplier q₀) z) := by
  intro C hNear
  obtain ⟨τ,p,d,hτ,_,hp,hd,_,_,hE,hU,hF⟩ :=
    actual_native_near_boundary_cayley_coordinate_subsequence hr b ρ hρ₀ hρ hDisk L hNear
  have hAff : nativeCayleyDiskRescaled (Complex.equivRealProdCLM.symm p/(r:ℂ)) (d/r) 0=
      fun z : P=>CE ((Complex.equivRealProdCLM.symm p/(r:ℂ))*
        (((d/r:ℝ):ℂ)+Complex.equivRealProdCLM.symm z)) := by
    funext z
    simp [nativeCayleyDiskRescaled,nativeCayleyRescaled,nativeCayleyDenom]
  rw [hAff] at hU hF
  refine ⟨τ,p,d,hτ,hp,hd,?_,hU,hF⟩
  intro n
  obtain ⟨h₁,h₂,h₃⟩ := hE n
  refine ⟨h₁,h₂,?_⟩
  intro z hz
  exact ⟨(h₃ z hz).1,(h₃ z hz).2.1⟩

theorem actual_hofer_cayley_characteristic_trace_raw {M : Type*}
    (r ρ : ℝ) (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    (u ι : P→M) (v : P→P) (a : P→ℝ) (height shift : ℝ) (K : Set P)
    (hK : MapsTo v {z : P|z.1^2+z.2^2≤r^2} K)
    (ha : ∀ w : P,w.1^2+w.2^2=r^2→a w=height)
    (hu : ∀ w : P,w.1^2+w.2^2=r^2→u w=ι (v w))
    (z : P) (hz : z.1=0) :
    let w := Complex.equivRealProdCLM.symm z
    let c := ρ/(2*r)
    let y := CE ((q*(r:ℂ))*((1+(c:ℂ)*w)/(1-(c:ℂ)*w)))
    y.1^2+y.2^2=r^2 ∧ a y-shift=height-shift ∧ u y=ι (v y) ∧ v y∈K :=
  actual_native_cayley_boundary_trace hr hρ q hq u ι v a height shift K hK ha hu z hz

theorem actual_hofer_cayley_interior_cr_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP 𝓘(ℝ,E) ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    (r ρ : ℝ) (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1) (shift : ℝ)
    (hC : {z : P|z.1^2+z.2^2≤r^2}⊆W)
    (hCR : ∀ z : P,z.1^2+z.2^2<r^2→CylindricalCRAt α R (J (u z)) u a z) :
    let c := ρ/(2*r)
    let T := fun z : P=>CE ((q*(r:ℂ))*((1+(c:ℂ)*Complex.equivRealProdCLM.symm z)/
      (1-(c:ℂ)*Complex.equivRealProdCLM.symm z)))
    ∀ z : P,z.1<0→CylindricalCRAt α R (J (u (T z))) (u∘T) (fun w=>a (T w)-shift) z :=
  actual_native_cayley_chart_interior_CR α R hR J hJ2 u a hW hu ha hr hρ q hq shift hC hCR

#print axioms actual_hofer_cayley_near_boundary_coordinates_raw
#print axioms actual_hofer_cayley_characteristic_trace_raw
#print axioms actual_hofer_cayley_interior_cr_raw
