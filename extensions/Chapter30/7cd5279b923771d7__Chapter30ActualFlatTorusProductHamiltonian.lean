import CannasHarness.Chapter30ActualFlatTorusProductAction

/-! Exact period-one Hamiltonian action on the native flat
counterexample's noncompact ambient product. The scalar moment is
the proper full real clock. The fixed-level volume comparison is
separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
attribute [local instance] actualFlatNativeCirclePairChartedSpace actual_flat_circle_pair_isManifold
attribute [local instance] actualFlatPrincipalThreeChartedSpace actual_flat_principal_three_isManifold
attribute [local instance] actualFlatFreeProductChartedSpace actual_flat_free_product_isManifold
local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "IC" => 𝓘(ℝ,EC)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => ActualFlatPrincipalThreeTorus
local notation "EP" => ActualFlatPrincipalThreeModel
local notation "IP" => 𝓘(ℝ,EP)
local notation "M" => ActualFlatFreeProduct
local notation "EM" => ActualFlatFreeProductModel
local notation "IM" => 𝓘(ℝ,EM)
local notation "ψ" => actualFlatTorusProductPhases

theorem actual_flat_torus_positive_clock_jet (p : M) (v : EM) :
    (show EM→L[ℝ]ℝ from mfderiv IM IR actualFlatTorusPositiveClock p) v=v.2 := by
  have h : (show EM→L[ℝ]ℝ from mfderiv IM IR (Prod.snd:M→ℝ) p)=
      ContinuousLinearMap.snd ℝ EP ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  exact DFunLike.congr_fun h v

private theorem flat_torus_same_projection_at_jet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (f : M→M) (hf : ContMDiff IM IM ∞ f)
    (q : M→X) (hq : ContMDiff IM 𝓘(ℝ,E) ∞ q) (h : q∘f=q) (m : M) (v : EM) :
    (show EM→L[ℝ]E from mfderiv IM 𝓘(ℝ,E) q (f m))
        ((show EM→L[ℝ]EM from mfderiv IM IM f m) v)=
      (show EM→L[ℝ]E from mfderiv IM 𝓘(ℝ,E) q m) v := by
  let A : EM→L[ℝ]EM := mfderiv IM IM f m
  let B : EM→L[ℝ]E := mfderiv IM 𝓘(ℝ,E) q (f m)
  have hJ : (show EM→L[ℝ]E from mfderiv IM 𝓘(ℝ,E) (q∘f) m)=B.comp A :=
    mfderiv_comp m (hq.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [h] at hJ
  exact (DFunLike.congr_fun hJ v).symm

theorem actual_flat_torus_product_symplectic_action :
    (ψ).IsSymplectic actualFlatTorusProductSymplectic := by
  intro g
  let f := (ψ).action g
  have hf : ContMDiff IM IM ∞ f := (ψ).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  funext p
  let D : EM→L[ℝ]EM := mfderiv IM IM f p
  have hb (v : EM) : (D v).1.1=v.1.1 := by
    have h := flat_torus_same_projection_at_jet f hf actualFlatTorusBaseProjection
      actual_flat_torus_base_projection_smooth rfl p v
    exact (actual_flat_torus_base_projection_jet (f p) (D v)).symm.trans
      (h.trans (actual_flat_torus_base_projection_jet p v))
  have ht (v : EM) : (D v).2=v.2 := by
    have h := flat_torus_same_projection_at_jet f hf actualFlatTorusPositiveClock
      actual_flat_torus_positive_clock_smooth rfl p v
    exact (actual_flat_torus_positive_clock_jet (f p) (D v)).symm.trans
      (h.trans (actual_flat_torus_positive_clock_jet p v))
  let b : Circle→Circle := fun z=>g*z
  have hbs : ContMDiff IC IC ∞ b := contMDiff_const.mul contMDiff_id
  let L : EC→L[ℝ]EC := mfderiv IC IC b p.1.2
  have hPh (v : EM) : (D v).1.2=L (v.1.2) := by
    let q := actualFlatTorusPhaseProjection
    have hq := actual_flat_torus_phase_projection_smooth
    let K : EM→L[ℝ]EC := mfderiv IM IC q p
    let U : EM→L[ℝ]EC := mfderiv IM IC q (f p)
    have H₁ : (show EM→L[ℝ]EC from mfderiv IM IC (q∘f) p)=U.comp D :=
      mfderiv_comp p (hq.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    have H₂ : (show EM→L[ℝ]EC from mfderiv IM IC (q∘f) p)=L.comp K :=
      mfderiv_comp p (hbs.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
    have he : U (D v)=L (K v) := DFunLike.congr_fun (H₁.symm.trans H₂) v
    change (show EM→L[ℝ]EC from mfderiv IM IC q (f p)) (D v)=
      L ((show EM→L[ℝ]EC from mfderiv IM IC q p) v) at he
    rw [actual_flat_torus_phase_projection_jet,actual_flat_torus_phase_projection_jet] at he
    exact he
  have hA (v : EM) : Form.eval₁ actualFlatPeriodOneCircleCovector (f p).1.2 (D v).1.2=
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 v.1.2 := by
    rw [hPh]
    exact actual_flat_period_one_circle_covector_invariant g p.1.2 v.1.2
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w=(![w 0,w 1]:Fin 2→EM) := by funext i; fin_cases i <;> rfl
  rw [hw]
  change Form.eval₂ (Form.pullback f actualFlatTorusProductTwoForm) p (w 0) (w 1)=
    Form.eval₂ actualFlatTorusProductTwoForm p (w 0) (w 1)
  rw [book_native_eval_two_form_pullback,actual_flat_torus_product_two_eval,actual_flat_torus_product_two_eval]
  change Form.eval₂ actualFlatCirclePairForm p.1.1 (D (w 0)).1.1 (D (w 1)).1.1+
      Form.eval₁ actualFlatPeriodOneCircleCovector (f p).1.2 (D (w 0)).1.2*(D (w 1)).2-
      Form.eval₁ actualFlatPeriodOneCircleCovector (f p).1.2 (D (w 1)).1.2*(D (w 0)).2=_
  rw [hb,hb,hA,hA,ht,ht]

theorem actual_flat_torus_original_period_one_ambient_jet (p : M) :
    (ψ).fundamental actualBookCircleGenerator p=((0,actualFlatCircleOrbitJet p.1.2),0) := by
  let j : ℝ→Circle := fun s=>actualBookCircleExp s*p.1.2
  let e : ℝ→P := fun s=>(p.1.1,j s)
  let J : ℝ→L[ℝ]EC := mfderiv IR IC j 0
  have hj : ContMDiff IR IC ∞ j := actual_book_circle_exp_smooth.mul contMDiff_const
  have hjD : HasMFDerivAt IR IC j 0 J := (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hQ : HasMFDerivAt IR I₂ (fun _ : ℝ=>p.1.1) 0 (0:ℝ→L[ℝ] E₂) :=
    hasMFDerivAt_const _ _
  have hE : HasMFDerivAt IR IP e 0 ((0:ℝ→L[ℝ]E₂).prod J) := by
    rw [modelWithCornersSelf_prod]
    exact hQ.prodMk hjD
  have hR : HasMFDerivAt IR IR (fun _ : ℝ=>p.2) 0 (0:ℝ→L[ℝ]ℝ) :=
    hasMFDerivAt_const _ _
  have hT : HasMFDerivAt IR IM (fun s : ℝ=>(ψ).action (actualBookCircleExp s) p) 0
      (((0:ℝ→L[ℝ]E₂).prod J).prod (0:ℝ→L[ℝ]ℝ)) := by
    rw [modelWithCornersSelf_prod]
    exact hE.prodMk hR
  let f := fun g : Circle=>(ψ).action g p
  have hf : ContMDiff IC IM ∞ f := (ψ).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hD := mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp))
    (actual_book_circle_exp_smooth.mdifferentiableAt (by simp))
  rw [actual_book_circle_exp_zero] at hD
  have hJ := DFunLike.congr_fun hD (1:ℝ)
  change (show ℝ→L[ℝ]EM from mfderiv IR IM
    (fun s : ℝ=>(ψ).action (actualBookCircleExp s) p) 0) 1=(ψ).fundamental actualBookCircleGenerator p at hJ
  have hJ' : (show ℝ→L[ℝ]EM from mfderiv IR IM
    (fun s : ℝ=>(ψ).action (actualBookCircleExp s) p) 0)=
      (((0:ℝ→L[ℝ]E₂).prod J).prod (0:ℝ→L[ℝ]ℝ)) := hT.mfderiv
  rw [hJ'] at hJ
  exact hJ.symm

theorem actual_flat_torus_original_period_one_hamiltonian :
    (ψ).IsHamiltonianWithGenerator actualFlatTorusProductSymplectic actualBookCircleGenerator := by
  refine ⟨actual_flat_torus_product_symplectic_action,actualFlatTorusPositiveClock,
    actual_flat_torus_positive_clock_smooth,?_⟩
  intro p v
  let v₀ : EM := v
  let D : EM→L[ℝ]ℝ := mfderiv IM IR actualFlatTorusPositiveClock p
  change D v₀=Form.eval₂ actualFlatTorusProductTwoForm p ((ψ).fundamental actualBookCircleGenerator p) v₀
  have h : D v₀=v₀.2 := actual_flat_torus_positive_clock_jet p v₀
  rw [h,actual_flat_torus_original_period_one_ambient_jet]
  rw [actual_flat_torus_product_two_eval,actual_flat_period_one_circle_covector_on_generator,
    actual_flat_circle_pair_form_eval]
  simp

#print axioms actual_flat_torus_product_symplectic_action
#print axioms actual_flat_torus_original_period_one_ambient_jet
#print axioms actual_flat_torus_original_period_one_hamiltonian
end CannasHarness.Smooth.Ch30NativeChern
