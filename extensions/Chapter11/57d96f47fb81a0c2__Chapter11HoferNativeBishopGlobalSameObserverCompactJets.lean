import CannasHarness.Chapter11HoferNativeBishopFullWindowObservedJetUniform

/-! Assemble the actual local windows on the same original plane.
A finite open subcover of each compact gives one common tail of
the existing C0 sequence, so no new diagonal or new limit is
required. The genuine native lift is the same in every chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19300000
set_option synthInstance.maxHeartbeats 1130000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

structure NativeBishopActualWholePlaneC1
    (j : M→V) (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P) (g : P→Y) (v : P→M)
    (α : Form E M 1) (X : SmoothVectorField E M) (J : M→E→L[ℝ]E) : Prop where
  actual_observation : ∀ z,j (v z)=(g z).2
  observed_C1 : ContDiff ℝ 1 g
  native_C1 : ContMDiff IP IC 1 (fun z=>((g z).1,v z))
  signed_native_CR : ∀ z,CylindricalCRAt α X (J (v z)) v (fun y=>(g y).1) z
  observed_values_compact : ∀ K : Set P,IsCompact K→
    TendstoUniformlyOn (fun n z=>(a n z,j (u n z))) g atTop K
  original_domains_compact : ∀ K : Set P,IsCompact K→∀ᶠ n in atTop,K⊆U n
  observed_operators_compact : ∀ K : Set P,IsCompact K→
    TendstoUniformlyOn (fun n=>fderiv ℝ (fun z=>(a n z,j (u n z)))) (fderiv ℝ g) atTop K

theorem native_bishop_same_sequence_whole_plane_C1_from_actual_windows
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P) (g : P→Y)
    (hC0 : TendstoLocallyUniformly (fun n z=>(a n z,j (u n z))) g atTop)
    (α : Form E M 1) (X : SmoothVectorField E M) (hX : IsReebVectorField α X) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (W : ∀ x : P,NativeBishopActualProjectedC0Window (E:=E) j u a U g x)
    (η : P→ℝ) (B : ∀ x,NativeBishopActualSmallSignedCRWindow (W x) α X J (η x))
    (hη : ∀ x,η x≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)) :
    ∃ v : P→M,NativeBishopActualWholePlaneC1 j u a U g v α X J := by
  classical
  let γ := fun x=>(B x).domainRadius/32
  let ρ := fun x=>γ x/2
  let v := (W 0).v
  let obs := fun n z=>(a n z,j (u n z))
  let c := fun z=>((g z).1,v z)
  have hγ (x : P) : 0<γ x := div_pos (B x).domain_pos (by norm_num)
  have hρ (x : P) : 0<ρ x := half_pos (hγ x)
  have hργ (x : P) : ρ x<γ x := half_lt_self (hγ x)
  have hSame (x : P) : (W x).v=v :=
    funext (fun z=>hInj (((W x).exact_v z).trans ((W 0).exact_v z).symm))
  have hLoc (x : P) := (B x).same_full_window_c1_and_observed_derivatives hj (hη x)
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hLoc z).1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hγ z)))
  have hNative : ContMDiff IP IC 1 c := by
    intro z
    have h₁ := (hLoc z).2.1.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hγ z)))
    rw [hSame z] at h₁
    exact h₁
  have hSigned (z : P) : CylindricalCRAt α X (J (v z)) v (fun y=>(g y).1) z := by
    have hA : DifferentiableAt ℝ (fun y=>(g y).1) z :=
      (contDiff_fst.comp hg).differentiable one_ne_zero z
    have hV : MDifferentiableAt IP IE v z :=
      ((contMDiff_snd.comp hNative) z).mdifferentiableAt one_ne_zero
    have hγW : γ z<(W z).radius :=
      (by dsimp [γ]; linarith [(B z).domain_pos] : γ z<(B z).domainRadius).trans (B z).domain_inside
    have hz : z∈ball z (γ z) := mem_ball_self (hγ z)
    have hzW := (W z).limit_true_window z (ball_subset_closedBall (ball_subset_ball hγW.le hz))
    obtain ⟨_,_,_,_,hEq⟩ := (B z).same_real_chart_local_C1_limit (hη z)
    have hS : ContMDiffOn IC 𝓘(ℝ,F) ∞ (W z).chart (W z).chart.source := (W z).smooth_forward
    have hI : ContMDiffOn 𝓘(ℝ,F) IC ∞ (W z).chart.symm (W z).chart.target := (W z).smooth_inverse
    rw [hSame z] at hzW hEq
    exact (actual_native_bishop_signed_CR_in_actual_projected_target α X hX J hJ (W z).chart
      hS hI v (fun y=>(g y).1) z hV hA hzW.1).2.2.mpr (hEq z hz)
  have hCover (K : Set P) (hK : IsCompact K) : ∃ I : Finset P,K⊆⋃ x∈I,ball x (ρ x) :=
    hK.elim_finite_subcover (fun x=>ball x (ρ x)) (fun _=>isOpen_ball)
      (fun z _=>mem_iUnion.mpr ⟨z,mem_ball_self (hρ z)⟩)
  have hDomains (K : Set P) (hK : IsCompact K) : ∀ᶠ n in atTop,K⊆U n := by
    obtain ⟨I,hI⟩ := hCover K hK
    have hTail : ∀ᶠ n in atTop,∀ x∈I,ball x (ρ x)⊆U n :=
      (Filter.eventually_all_finset I).mpr (fun x _=>
        (B x).same_actual_rows.mono (fun _ hn=>(ball_subset_ball ((hργ x).trans
          (by dsimp [γ]; linarith [(B x).domain_pos] : γ x<(B x).domainRadius)).le).trans
            (ball_subset_closedBall.trans hn.1)))
    filter_upwards [hTail] with n hn z hz
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.1 (hI hz)
    exact hn x hx hz'
  have hCompact (K : Set P) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n=>fderiv ℝ (obs n)) (fderiv ℝ g) atTop K := by
    obtain ⟨I,hI⟩ := hCover K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hTail : ∀ᶠ n in atTop,∀ x∈I,∀ z∈closedBall x (ρ x),
        dist (fderiv ℝ g z) (fderiv ℝ (obs n) z)<ε :=
      (Filter.eventually_all_finset I).mpr (fun x _=>
        Metric.tendstoUniformlyOn_iff.mp ((hLoc x).2.2 (ρ x) (hργ x)) ε hε)
    filter_upwards [hTail] with n hn z hz
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.1 (hI hz)
    exact hn x hx z (ball_subset_closedBall hz')
  exact ⟨v,(W 0).exact_v,hg,hNative,hSigned,
    tendstoLocallyUniformly_iff_forall_isCompact.mp hC0,hDomains,hCompact⟩

#print axioms native_bishop_same_sequence_whole_plane_C1_from_actual_windows
end CannasHarness.Smooth.Ch11HoferNativeBubble
