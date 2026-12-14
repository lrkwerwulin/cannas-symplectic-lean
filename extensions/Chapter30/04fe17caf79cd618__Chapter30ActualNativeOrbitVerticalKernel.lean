import CannasHarness.Chapter30ActualNativeCenteredOrbitPhaseGerm

/-! Differentiate the genuine centered phase inverse. Its class
component is the actual quotient projection, so a genuine vertical
tangent vector is a true orbit derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X] [T2Space X]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G] [ContinuousSMul G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "Ix" => (ModelWithCorners.prod IV IQ)
variable {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)

include S hFree in
/-- Equality of the kernel of the **literal** class projection's
differential with the literal native orbit differential image.
The reverse containment uses the actual recovered smooth phase,
not a dimension count or the existence of a local section alone. -/
theorem projection_jet_kernel_eq_orbit
    (hp : ContMDiff IX IQ ∞ p)
    (hA : ContMDiff ((IV).prod IX) IX ∞ (fun z : G×X => z.1 • z.2))
    (hO : Injective (mfderiv IV IX (fun a : G => a • x) (1:G) : V →L[ℝ] E)) :
    (mfderiv IX IQ p x : E →L[ℝ] H).ker =
      (mfderiv IV IX (fun a : G => a • x) (1:G) : V →L[ℝ] E).range := by
  let θ : X → G := S.phaseGerm hFree
  let η : X → G×Q := fun z => (θ z,p z)
  let f : G×Q → X := fun z => z.1 • S.germ z.2
  let b : G×Q := (1,p x)
  let j : G → G×Q := fun a => (a,p x)
  let o : G → X := fun a => a • x
  let dθ : E →L[ℝ] V := mfderiv IX IV θ x
  let DP : E →L[ℝ] H := mfderiv IX IQ p x
  let DF : (V×H) →L[ℝ] E := mfderiv Ix IX f b
  let DO : V →L[ℝ] E := mfderiv IV IX o (1:G)
  have hη : ContMDiffAt IX Ix ∞ η x := S.phase_product_germ_smooth_at hFree hp hA hO
  have hθ : ContMDiffAt IX IV ∞ θ x :=
    contMDiffAt_fst.comp x hη
  have hηb : η x = b := Prod.ext (S.phase_germ_center hFree) rfl
  have hηD : HasMFDerivAt IX Ix η x (dθ.prod DP) :=
    ((hθ.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
      ((hp.mdifferentiableAt (by simp)).hasMFDerivAt)
  have hF : ContMDiffAt Ix IX ∞ f b := by
    have hS : ContMDiffAt Ix IX ∞ (fun z : G×Q => S.germ z.2) b :=
      S.germ_smooth_at.comp b contMDiffAt_snd
    exact (hA _).comp b (contMDiffAt_fst.prodMk hS)
  have hFη : MDifferentiableAt Ix IX f (η x) := hηb.symm ▸ hF.mdifferentiableAt (by simp)
  have hInv : f ∘ η =ᶠ[𝓝 x] id := S.phase_germ_action hFree
  have hDF : DF.comp (dθ.prod DP) = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_comp (I:=IX) (I':=Ix) (I'':=IX) (f:=η) (g:=f) x
      hFη hηD.mdifferentiableAt
    rw [hηb,hηD.mfderiv] at h
    exact h.symm.trans ((hInv.mfderiv_eq (I:=IX) (I':=IX)).trans mfderiv_id)
  have hJ : HasMFDerivAt IV Ix j (1:G) (ContinuousLinearMap.inl ℝ V H) :=
    (hasMFDerivAt_id (I:=IV) (1:G)).prodMk
      (hasMFDerivAt_const (I:=IV) (I':=IQ) (p x) (1:G))
  have hjo : f ∘ j = o := by
    funext a
    change a • S.germ (p x) = a • x
    rw [S.germ_center]
  have hHor (v : V) : DF (v,0) = DO v := by
    have h := ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp (1:G) hJ).mfderiv
    change (mfderiv IV IX (f ∘ j) (1:G) : V →L[ℝ] E) =
      DF.comp (ContinuousLinearMap.inl ℝ V H) at h
    rw [hjo] at h
    exact (DFunLike.congr_fun h v).symm
  have ho : ContMDiffAt IV IX ∞ o (1:G) :=
    (hA ((1:G),x)).comp (1:G) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hClass : p ∘ o = fun _ => p x := funext fun a => book_actual_fixed_orbit_class_smul G a x
  have hKill : DP.comp DO = 0 := by
    have h := mfderiv_comp (I:=IV) (I':=IX) (I'':=IQ) (f:=o) (g:=p) (1:G)
      (hp.mdifferentiableAt (by simp)) (ho.mdifferentiableAt (by simp))
    have hn : o 1 = x := one_smul G x
    rw [hn,hClass] at h
    exact h.symm.trans mfderiv_const
  change DP.ker = DO.range
  ext u
  change DP u = 0 ↔ ∃ d : V, DO d = u
  constructor
  · intro hu
    have hVal : DF (dθ u,DP u) = u := DFunLike.congr_fun hDF u
    rw [hu] at hVal
    exact ⟨dθ u,(hHor (dθ u)).symm.trans hVal⟩
  · rintro ⟨d,rfl⟩
    exact DFunLike.congr_fun hKill d

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
