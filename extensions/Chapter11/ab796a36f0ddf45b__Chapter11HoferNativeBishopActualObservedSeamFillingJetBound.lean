import CannasHarness.Chapter11HoferNativeBishopCompactActualObservedFillingInverse

/-! The actual seam restriction is used only tangentially.
The native compact filling inverse-on-image bound and the previously
checked closed-left observation cap bound the true normalized
prelimit filling jets, without a regular seam or a limit jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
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

theorem actual_native_bishop_all_selected_cayley_seam_filling_tangent_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    {Q : Set P} (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K⊆Q)
    (hι : ContMDiffOn IP IE ∞ ι Q)
    (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hObs : ∀ p∈K,Injective (mfderiv IE IV j (ι p))) :
    ∃ C>0,∀ (n : ℕ) (t : ℝ),
      let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
      let f := fun z=>F.filling (n+S.tail) (T z)
      let z : P := (0,t)
      f z∈K ∧
      HasDerivAt (fun s : ℝ=>f (0,s)) (fderiv ℝ f z domainT) t ∧
      ‖fderiv ℝ f z domainT‖≤C := by
  obtain ⟨C,hC,hInv⟩ := native_bishop_compact_actual_observed_filling_derivative_inverse_bound
    ι j hj hK hQ hKQ hι hImm hObs
  refine ⟨C*8,mul_pos hC (by norm_num),?_⟩
  intro n t
  let k := n+S.tail
  let ρ := S.scale n
  let b := S.center n
  let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
  let f := fun z=>F.filling k (T z)
  let l := fun s : ℝ=>((0,s):P)
  let z := l t
  let o := nativeBishopSelectedCayleyObserved F j 0 S.center S.scale k n
  have hLine : HasDerivAt l domainT t := by
    simpa [l,domainT] using (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)
  have hz (s : ℝ) : l s∈nativeBishopClosedCayleyLeft := show (0:ℝ)≤0 from le_rfl
  have hy (s : ℝ) : T (l s)∈nativeHoferRoundClosedDisk r :=
    actual_native_bishop_Cayley_closed_left_maps_true_disk hr ρ (S.scale_pos n) b (hz s)
  have hCircle (s : ℝ) : T (l s)∈nativeRoundBoundary r :=
    ((native_cayley_cartesian_bijective_boundary hr (S.scale_pos n) _
      (native_cayley_radial_dir_unit b)).mapsTo (show (l s).1=0 from rfl)).1
  have hF (s : ℝ) : f (l s)∈K := F.filling_image k (hy s)
  have hIn : T z∈F.neighborhood k := F.roundClosed_subset k (hy t)
  have hDfill : DifferentiableAt ℝ (F.filling k) (T z) :=
    ((F.filling_smooth k (T z) hIn).contDiffAt
      ((F.isOpen_neighborhood k).mem_nhds hIn)).differentiableAt (by simp)
  have hDT : DifferentiableAt ℝ T z :=
    (native_cayley_left_hasFDerivAt hr (S.scale_pos n) _ z (hz t)).differentiableAt
  have hDf : DifferentiableAt ℝ f z := hDfill.comp z hDT
  have hL := hDf.hasFDerivAt.comp_hasDerivAt t hLine
  have hKz : f z∈K := hF t
  have hSince := (hInv (f z) hKz).1.hasFDerivAt.comp_hasDerivAt t hL
  have hD := (actual_native_bishop_selected_cayley_observation_closes_left_row F hr j hj 0 S n).2.1 z (hz t)
  have hRo : DifferentiableAt ℝ o z := hD.1
  have hRL := hRo.hasFDerivAt.comp_hasDerivAt t hLine
  have hObserved : HasDerivAt (fun s=>(o (l s)).2) ((fderiv ℝ o z domainT).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t hRL
  have he : (j∘ι)∘(f∘l)=(fun s=>(o (l s)).2) := by
    funext s
    change j (ι (F.filling k (T (l s))))=j (F.projection k (T (l s)))
    rw [F.boundary_filling k _ (hCircle s)]
  have hDif : fderiv ℝ (j∘ι) (f z) (fderiv ℝ f z domainT)=(fderiv ℝ o z domainT).2 := by
    change HasDerivAt ((j∘ι)∘(f∘l)) (fderiv ℝ (j∘ι) (f z) (fderiv ℝ f z domainT)) t at hSince
    rw [he] at hSince
    exact hSince.deriv.symm.trans hObserved.deriv
  have hTnorm : ‖domainT‖=1 := by norm_num [domainT,Prod.norm_def]
  have hNorm : ‖(fderiv ℝ o z domainT).2‖≤8 :=
    (norm_snd_le _).trans (((fderiv ℝ o z).le_opNorm_of_le hTnorm.le).trans_eq
      (mul_one ‖fderiv ℝ o z‖) |>.trans (hD.2))
  have hBound := (hInv (f z) hKz).2.2 (fderiv ℝ f z domainT)
  rw [hDif] at hBound
  exact ⟨hKz,hL,hBound.trans (mul_le_mul_of_nonneg_left hNorm hC.le)⟩

#print axioms actual_native_bishop_all_selected_cayley_seam_filling_tangent_cap
end CannasHarness.Smooth.Ch11HoferNativeBubble

