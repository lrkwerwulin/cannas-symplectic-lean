import CannasHarness.Chapter30ActualRankOneOriginalReferenceTopFrame

/-! Actual principal product-chart differential and exact one-orbit
kernel. This is the linear mixed-clock nondegeneracy criterion, not
an assumed symplectic slice normal form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualReferenceTopFrame Ch30ActualTopWedge

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,E)

/-- No normal-plane splitting is assumed. The actual mixed pairing
with the positive physical clock proves that each possible null
vector first lies in the level, then in the true orbit direction,
then vanishes. -/
theorem actual_signed_clock_nd_of_orbit_kernel
    (B : (F×ℝ) [⋀^Fin 2]→L[ℝ]ℝ) (A : E [⋀^Fin 2]→L[ℝ]ℝ)
    (d : F→L[ℝ]E) (X : F) (hJ : Surjective d)
    (hKer : ∀ u, d u=0 → ∃ a : ℝ, u=a • X)
    (hN : ∀ v : F×ℝ, B ![(X,0),v]=v.2)
    (hR : ∀ u v : F,B ![(u,0),(v,0)]=A ![d u,d v])
    (hA : ∀ u : E, (∀ v : E,A ![u,v]=0) → u=0) :
    ∀ u : F×ℝ, (∀ v : F×ℝ,B ![u,v]=0) → u=0 := by
  let C := actualAlternatingTwoBilin B.toAlternatingMap
  have hC : C.IsAlt := actual_alternating_two_bilin_isAlt B.toAlternatingMap
  intro u hu
  have hClock : u.2=0 := by
    have he := hC.neg_eq u (X,0)
    change -B ![u,(X,0)] = B ![(X,0),u] at he
    rw [hu,neg_zero,hN] at he
    exact he.symm
  have heu : u=(u.1,0) := Prod.ext rfl hClock
  have huJ : d u.1=0 := by
    apply hA
    intro v
    obtain ⟨z,hz⟩ := hJ v
    calc
      A ![d u.1,v]=B ![(u.1,0),(z,0)] := by rw [hR,hz]
      _ = B ![u,(z,0)] := by rw [←heu]
      _ = 0 := hu _
  obtain ⟨a,ha⟩ := hKer u.1 huJ
  have hU : u=a • ((X,0):F×ℝ) := by
    rw [heu]
    exact Prod.ext ha (by simp)
  have H := hu ((0:F),(1:ℝ))
  change C u (0,1)=0 at H
  rw [hU,C.smul_left] at H
  change a • B ![(X,0),(0,1)]=0 at H
  rw [hN,smul_eq_mul,mul_one] at H
  rw [hU,H,zero_smul]

variable [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {π : P→Q} {act : SmoothAction StockCircleModel Circle F P}
/-- The genuine phase map provides the full native tangent basis at
every actual representative, including points not centered at the
unit section of a chart. -/
theorem actual_native_principal_projection_orbit_kernel
    (A : BookNativeStockCircleAtlas (E:=E) π act) (hInv : ∀ g p,π (act.action g p)=π p)
    (hDim : Module.finrank ℝ F=1+Module.finrank ℝ E)
    (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) (p : P) :
    let d : F→L[ℝ]E := mfderiv IP IQ π p
    Surjective d ∧ (∀ v : F,d v=0 ↔ ∃ a : ℝ,v=a • bookNativePrincipalVertical act p) := by
  let q := π p
  obtain ⟨i,hi⟩ := A.cover.covers q
  let g := A.coord i p
  have hp : bookNativeTranslatedSection A i g q=p := A.coordRecovers i p hi
  let d : F→L[ℝ]E := mfderiv IP IQ π p
  let J := bookNativePrincipalPhysicalJet A i g q
  let X := bookNativePrincipalVertical act p
  have hJ := (book_native_physical_jet_full_frame A hInv hDim i g q hi α hα).2
  have hX : J (1,0)=X := by
    rw [show J=bookNativePrincipalPhysicalJet A i g q from rfl,
      book_native_principal_physical_jet_vertical A i g q hi,hp]
  have hD : ∀ w : ℝ×E,d (J w)=w.2 := by
    have he := book_native_projection_comp_physical_jet A hInv i g q hi
    rw [hp] at he
    exact fun w=>DFunLike.congr_fun he w
  have hDX : d X=0 := by rw [←hX,hD]
  refine ⟨fun y=>⟨J (0,y),hD (0,y)⟩,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨u,hu⟩ := hJ v
    have hU₂ : u.2=0 := by rw [←hD,hu,hv]
    have he : u=u.1 • ((1:ℝ),(0:E)) := Prod.ext (by simp) (by simpa using hU₂)
    refine ⟨u.1,?_⟩
    calc
      v=J u := hu.symm
      _=u.1 • X := by
        have h := congrArg J he
        rw [J.map_smul,hX] at h
        exact h
  · rintro ⟨a,rfl⟩
    rw [d.map_smul,hDX,smul_zero]

#print axioms actual_signed_clock_nd_of_orbit_kernel
#print axioms actual_native_principal_projection_orbit_kernel
end CannasHarness.Smooth.Ch30ActualFullSignedBand
