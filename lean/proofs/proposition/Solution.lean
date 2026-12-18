import Target
import GammaComparisons

theorem wishpool_solution : wishpool_target_prop :=
  UnicyclicAsymptotic.target 9 fun _ hn _ h => UnicyclicCases.comparisons hn h
