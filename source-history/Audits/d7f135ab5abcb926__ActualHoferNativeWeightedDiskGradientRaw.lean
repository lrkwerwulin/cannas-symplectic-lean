import CannasHarness.Chapter11HoferNativeWeightedGradientRescaling

/-! Literal boundary-distance, compact maximum, and actual
recentered native first derivatives on the rescaled domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Function Manifold Bundle Metric
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => ℝ×ℝ
local notation "IP" => 𝓘(ℝ,P)

theorem actual_hofer_fixed_disk_weighted_gradient_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (r : ℝ) (hr : 0<r) (W : ℕ→Set P) (hW : ∀ n,IsOpen (W n))
    (hCover : ∀ n,{z : P|z.1^2+z.2^2≤r^2}⊆W n)
    (u : ℕ→P→M) (a : ℕ→P→ℝ)
    (hu : ∀ n,ContMDiffOn IP 𝓘(ℝ,E) ∞ (u n) (W n)) (ha : ∀ n,ContDiffOn ℝ ∞ (a n) (W n))
    (σ : TangentBundle 𝓘(ℝ,E) M→ℝ) (hσ : Continuous σ) (hσ₀ : ∀ w,0≤σ w)
    (hσScale : ∀ (p : M) (c : ℝ) (w : E),0≤c→
      σ (⟨p,c • w⟩ : TangentBundle 𝓘(ℝ,E) M)=c*σ (⟨p,w⟩ : TangentBundle 𝓘(ℝ,E) M))
    (q : ℕ→P) (hq : ∀ n,(q n).1^2+(q n).2^2<r^2) :
    let D : Set P := {z|z.1^2+z.2^2<r^2}
    let K : Set P := {z|z.1^2+z.2^2≤r^2}
    let C : Set P := {z|z.1^2+z.2^2=r^2}
    let G := fun (f : P→M) (h : P→ℝ) (z : P)=>
      max (‖fderiv ℝ h z ((1,0):P)‖+σ ⟨f z,mfderiv IP 𝓘(ℝ,E) f z ((1,0):P)⟩)
          (‖fderiv ℝ h z ((0,1):P)‖+σ ⟨f z,mfderiv IP 𝓘(ℝ,E) f z ((0,1):P)⟩)
    Tendsto (fun n=>infDist (q n) C*G (u n) (a n) (q n)) atTop atTop →
    frontier D=C ∧ (∀ p∈K,infDist p C=infDist p Dᶜ) ∧
    ∃ N : ℕ, ∃ b : ℕ→P, ∃ ρ δ : ℕ→ℝ,
      let T := fun n z=>b n+ρ n • z
      let f := fun n : ℕ=>u (n+N)∘T n
      let h := fun n z=>a (n+N) (T n z)-a (n+N) (b n)
      (∀ n,b n∈D ∧ IsMaxOn (fun z=>infDist z C*G (u (n+N)) (a (n+N)) z) K (b n) ∧
         0<ρ n ∧ ρ n=(G (u (n+N)) (a (n+N)) (b n))⁻¹ ∧
         0<δ n ∧ δ n=infDist (b n) C/2 ∧
         h n (0:P)=0 ∧ G (f n) (h n) (0:P)=1 ∧
         (∀ z∈ball (0:P) (δ n/ρ n),T n z∈D ∧ G (f n) (h n) z≤2)) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun n=>δ n/ρ n) atTop atTop ∧
      (∀ L : ℝ,∀ᶠ n : ℕ in atTop,∀ z∈closedBall (0:P) L,T n z∈D ∧ G (f n) (h n) z≤2) := by
  intro D K C G h
  exact ⟨native_round_disk_frontier hr,fun _ hp=>native_round_boundary_dist_eq_compl hp,
    actual_native_fixed_round_disk_weighted_gradient_rescaling hr W hW hCover u a hu ha σ hσ hσ₀ hσScale q hq h⟩

theorem actual_hofer_fixed_disk_rescaled_boundary_raw
    (r ρ : ℝ) (hr : 0<r) (hρ : 0<ρ) (a : P→ℝ) (b : P) (c : ℝ)
    (hc : ∀ z : P,z.1^2+z.2^2=r^2→a z=c) :
    let T := fun z : P=>b+ρ • z
    let D : Set P := {z|z.1^2+z.2^2<r^2}
    let C : Set P := {z|z.1^2+z.2^2=r^2}
    frontier (T ⁻¹' D)=T ⁻¹' C ∧
    (∀ z∈frontier (T ⁻¹' D),a (T z)-a b=c-a b) :=
  ⟨native_bubble_round_rescaled_frontier hr b hρ,
    native_bubble_round_rescaled_boundary_height hr a b hρ c hc⟩

#print axioms actual_hofer_fixed_disk_weighted_gradient_raw
#print axioms actual_hofer_fixed_disk_rescaled_boundary_raw
