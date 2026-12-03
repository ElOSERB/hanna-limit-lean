import Std

/-! Exact finite arithmetic used for the starting bound in the analysis of
Hanna's exponential square-weight family. This file alone is **not** a
formalization of the asymptotic theorem. -/
namespace HannaCertificate

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- Each entry is computed by the integer convolution
P(n)=n * sum_{j=1}^{n-1} j P(j) P(n-j). -/
def extend (xs : Array Nat) : Array Nat :=
  let n := xs.size
  xs.push (n * ((List.range n).map fun j =>
    if j = 0 then 0 else j * xs[j]! * xs[n-j]!).sum)

def table : Nat → Array Nat
  | 0 => #[0,1]
  | k+1 => extend (table k)

theorem table_size (k : Nat) : (table k).size = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [table,extend,ih]

/- The count and correctness of each row are exact, not floating point.
n>=2 is the range of the recurrence; P(1)=1 is the seed. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_bound : (List.range 65).all (fun n =>
    decide ((table 63)[n]! ≤ (fact n)^2)) = true := by decide

#print axioms prefix_bound
end HannaCertificate
